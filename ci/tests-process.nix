# THE PER-PROCESS RUNNER. Evaluates each cell in `tests-process-cells.nix` in its OWN evaluator
# process and asserts on the exit status, the printed value and the evaluator's statistics —
# gen-bind's `ci/tests-process.nix` is the pattern. A count is evidence only for the evaluator that
# computed it, so as `apps.<system>.tests-process` it calls the `nix-instantiate` on PATH, and
# gen-harness's `ci --tests-process` runs it in every column of `evaluators.yml`. Locally:
#   nix develop ./ci --command ci --tests-process
#
# gen-graph and gen-identity are read off gen-scope's own `inputs`, the edges `flake.lock` already
# records, so the plane adds no pin.
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    {
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" (
        ''
          set -e
          # The tools the body calls, declared rather than ambient — and never an evaluator.
          export PATH=${
            pkgs.lib.makeBinPath [
              pkgs.coreutils
              pkgs.gnugrep
              pkgs.gnused
            ]
          }:$PATH
          export cells=${./tests-process-cells.nix} libSrc=${../lib} fixtures=${./tests/_fixtures}
          export genPreludeSrc=${inputs.gen-prelude} genAlgebraSrc=${inputs.gen-algebra}
          export genGraphSrc=${inputs.gen-scope.inputs.gen-graph} genScopeSrc=${inputs.gen-scope}
          export genIdentitySrc=${inputs.gen-scope.inputs.gen-identity}
          # A fresh working directory per run (gen-harness `process-plane.nix`).
          TMPDIR=$(mktemp -d) out=$(mktemp)
          export TMPDIR out
          trap 'rm -rf "$TMPDIR" "$out"' EXIT
          cd "$TMPDIR"
          # The evaluator the cells run under, from this process and the binary they call.
          echo "evaluator: $(nix-instantiate --version | sed -n 1p)"
          # Its family, projected from that line as gen-merge's registers key a column.
          evaluatorFamily=$(nix-instantiate --version | sed -n 1p | sed -nE 's/^nix-instantiate \((Determinate|Lix|Nix)[ ,)].*/\1/p')
          [ -n "$evaluatorFamily" ] || {
            echo "tests-process: CONTROL FAILED: no evaluator family of Nix, Determinate and Lix in '$(nix-instantiate --version | sed -n 1p)'" >&2
            exit 2
          }
          # A count is defined only for a serial run, so every cell below (`at`, whose statistics are a
          # command prefix) is serial. The options are resolved once (gen-harness `lib.serialEval`).
          # shellcheck disable=SC1091
          source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
          serialEvalOptions "$(command -v nix-instantiate)" || {
            echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
            exit 2
          }
          echo "tests-process: serial options: ''${SERIAL_EVAL[*]:-(none)}"
        ''
        + ''
          export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log
          ran=0
          die() {
            echo "tests-process: FAILED at cell $1: $2" >&2
            exit 1
          }
          # statField <field>: one integer field of the statistics just written. A field that is absent is
          # COULD NOT MEASURE, never a zero.
          statField() {
            v=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o "\"$1\":[0-9]*" | head -1 | cut -d: -f2 || true)
            [ -n "$v" ] || die "$cell" "could not measure: no $1 in the statistics"
            echo "$v"
          }
          # at <arm> <n> <expected value>: runs one cell in its own process with the evaluator's
          # statistics on, and leaves `thunks`, `calls`, `primops` and `bytes` set: nrThunks,
          # nrFunctionCalls, nrPrimOpCalls, and the allocated bytes of values, environments, sets and
          # lists. Statistics that were not written die as COULD NOT MEASURE.
          at() {
            cell=$1
            rm -f "$TMPDIR/stats"
            rc=0
            val=$(NIX_SHOW_STATS=''${4:-1} NIX_SHOW_STATS_PATH="$TMPDIR/stats" \
              nix-instantiate "''${SERIAL_EVAL[@]}" --eval --strict --readonly-mode \
              --argstr arm "$1" \
              --argstr libSrc "$libSrc" \
              --argstr genPreludeSrc "$genPreludeSrc" \
              --argstr genAlgebraSrc "$genAlgebraSrc" \
              --argstr genGraphSrc "$genGraphSrc" \
              --argstr genIdentitySrc "$genIdentitySrc" \
              --argstr genScopeSrc "$genScopeSrc" \
              --argstr fixtures "$fixtures" \
              --argstr n "$2" \
              "$cells" 2> "$TMPDIR/err") || rc=$?
            ran=$((ran + 1))
            [ "$rc" -eq 0 ] || die "$1" "n=$2: expected exit 0, got $rc: $(grep error "$TMPDIR/err" | head -2)"
            [ "$val" = "$3" ] || die "$1" "n=$2: expected $3, got '$val'"
            [ "''${4:-1}" = 1 ] || return 0
            [ -s "$TMPDIR/stats" ] || die "$1" "n=$2: could not measure, no statistics written"
            thunks=$(statField nrThunks)
            calls=$(statField nrFunctionCalls)
            primops=$(statField nrPrimOpCalls)
            bytes=0
            for kind in values envs sets list; do
              b=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o "\"$kind\":{[^}]*}" | grep -o '"bytes":[0-9]*' | cut -d: -f2 || true)
              [ -n "$b" ] || die "$1" "n=$2: could not measure: no $kind bytes in the statistics"
              bytes=$((bytes + b))
            done
          }

          # THE SUCCESS PATH OF A POLICY BODY, HELD EXACTLY. One body of n admitted clauses,
          # constructed and forced deep, at n = 1 and n = 32; the pin is the growth between them in
          # four counters, per evaluator family, so a single thunk, call or primop call added per
          # clause on the success path reds every column. The thunk, call and primop figures agree
          # across the three families; the bytes differ by family. A core refusal's conversion
          # (`fromCore`) runs only on a refusal,
          # so this pin holds it off the success path. A move in either direction re-anchors the
          # figures in the same change.
          case $evaluatorFamily in
            Lix) want="43617 27745 38874 1064168" ;;
            Determinate) want="43617 27745 38874 1955976" ;;
            *) want="43617 27745 38874 1955480" ;;
          esac
          at body-admitted 1 false
          t1=$thunks c1=$calls p1=$primops b1=$bytes
          at body-admitted 32 false
          got="$((thunks - t1)) $((calls - c1)) $((primops - p1)) $((bytes - b1))"
          echo "body-success-cost: from 1 to 32 clauses, $got thunks / calls / primop calls / bytes (pinned $want, $evaluatorFamily; at 1: $t1 / $c1 / $p1 / $b1)"
          [ "$((thunks - t1))" -gt 0 ] && [ "$((bytes - b1))" -gt 0 ] \
            || die body-success-cost "could not measure: 31 more clauses cost nothing ($t1 / $thunks thunks, $b1 / $bytes bytes)"
          [ "$got" = "$want" ] \
            || die body-success-cost "the success path of a policy body moved: $got from 1 to 32 clauses, pinned $want ($evaluatorFamily); re-anchor in the same change only after reading why"

          # EQUAL SETS ROUND ONE REGISTERED FUNCTION COST THE SAME FOR EACH FURTHER BODY. Each is compared with the
          # one that stands for its digest and not with each other, so the growth is a line: the pin is what 12
          # bodies add to 4 and what 48 add to 16, in the four counters, per evaluator family. Compared pair by
          # pair, the second is nine times the first and not four.
          case $evaluatorFamily in
            Lix) want="31226 23444 27814 836912 124958 93872 111262 3360704" ;;
            Determinate) want="31226 23444 27814 1489056 124958 93872 111262 5969536" ;;
            *) want="31226 23444 27814 1489056 124958 93872 111262 5969536" ;;
          esac
          got=
          at equal-sets-round-a-registered-function 4 '"2 1"'
          for n in 16 64; do
            t1=$thunks c1=$calls p1=$primops b1=$bytes
            at equal-sets-round-a-registered-function "$n" '"2 1"'
            got="$got$((thunks - t1)) $((calls - c1)) $((primops - p1)) $((bytes - b1)) "
          done
          echo "equal-sets-cost: from 4 to 16 and from 16 to 64 bodies, $got thunks / calls / primop calls / bytes (pinned $want, $evaluatorFamily)"
          [ "$((thunks - t1))" -gt 0 ] || die equal-sets-cost "could not measure: 48 more bodies cost nothing"
          [ "$got" = "$want " ] \
            || die equal-sets-cost "what a further body with an equal set costs moved: $got, pinned $want ($evaluatorFamily); re-anchor in the same change only after reading why"

          # A FURTHER BODY THAT GIVES A NAME COSTS THE SAME HOWEVER MANY STAND AT ITS PLACE. With `suppliedFact`,
          # a firing asks which of the names it did not find are its own, never which of all the names at its
          # place are. Each doubling from 64 to 512 bodies adds the pinned figure once for each added body, in
          # the four counters, per evaluator family.
          case $evaluatorFamily in
            Lix) want="1316 826 939 33264" ;;
            Determinate) want="1316 826 939 58944" ;;
            *) want="1316 826 939 58928" ;;
          esac
          at names-given 64 128
          for n in 128 256 512; do
            t1=$thunks c1=$calls p1=$primops b1=$bytes
            at names-given "$n" "$((2 * n))"
            added=$((n / 2))
            got="$((thunks - t1)) $((calls - c1)) $((primops - p1)) $((bytes - b1))"
            read -r pt pc pp pb <<< "$want"
            line="$((pt * added)) $((pc * added)) $((pp * added)) $((pb * added))"
            echo "names-given-cost: from $added to $n bodies, $got thunks / calls / primop calls / bytes (pinned $line, $evaluatorFamily)"
            [ "$((thunks - t1))" -gt 0 ] || die names-given-cost "could not measure: $added more bodies cost nothing"
            [ "$got" = "$line" ] \
              || die names-given-cost "what a further body that gives a name costs moved: $got from $added to $n bodies, pinned $line ($evaluatorFamily); re-anchor in the same change only after reading why"
          done

          # Count calls at the two peer comparisons in place(). The private copy changes only
          # the trace result around each call. Price the uninstrumented tree in its own process.
          armComparison() {
            expression=$1 label=$2 target=$3
            matches=$(grep -Fo -- "$expression" "$target" | wc -l)
            [ "$matches" = 1 ] || die comparisons "expected one site for $label, saw $matches"
            pattern=$(printf '%s' "$expression" | sed 's/[.]/\\./g')
            sed -i "s/$pattern/(builtins.trace \"$label\" (&))/" "$target"
            grep -Fq -- "(builtins.trace \"$label\" ($expression))" "$target" \
              || die comparisons "could not arm $label"
          }

          traceCount() {
            rc=0
            count=$(grep -Fxc -- "trace: $1" "$TMPDIR/err") || rc=$?
            [ "$rc" -le 1 ] || die comparisons "could not count $1: grep exited $rc"
            printf '%s' "$count"
          }

          cells=${./tests-inexact-process-cells.nix}
          cleanLib=$libSrc
          mkdir "$TMPDIR/traced"
          cp -r "$cleanLib/." "$TMPDIR/traced/"
          chmod u+w "$TMPDIR/traced" "$TMPDIR/traced/views.nix"
          armComparison 'values.alike g (entry p.first)' gen-program-alike "$TMPDIR/traced/views.nix"
          # The exact-match call occurs in an if condition, so the trace needs parentheses.
          armComparison 'values.proved (entry peers.exact) g' gen-program-proved "$TMPDIR/traced/views.nix"
          for arm in overwritten opaque float-argument float-in-set float-in-list float-beside-mint registered-again shared-whole; do
            for n in 4 16 64; do
              alike=0 proved=0
              case $arm in
                overwritten) told="2 $n"; alike=$((n * (n - 1) / 2)) ;;
                opaque) told="1 $n"; alike=$((n * (n - 1) / 2)) ;;
                float-argument|float-in-set|float-in-list) told="2.5 1"; proved=$((n - 1)) ;;
                float-beside-mint) told="1.5 1"; proved=$((n - 1)) ;;
                registered-again) told="3 1"; proved=$((n - 1)) ;;
                shared-whole) told="1 $n"; alike=$((n - 1)) ;;
              esac
              libSrc=$cleanLib
              at "$arm" "$n" "\"$told\""
              got="$thunks $calls $primops $bytes"
              want=$(grep -F -- "$evaluatorFamily $arm $n " ${./tests-inexact-process-pins.txt}) \
                || die "$arm" "missing cost pin for $evaluatorFamily n=$n"
              [ "$want" = "$evaluatorFamily $arm $n $got" ] \
                || die "$arm" "n=$n: measured $got, pinned $want"
              libSrc="$TMPDIR/traced"
              at "$arm" "$n" "\"$told\"" 0
              alikeCount=$(traceCount gen-program-alike)
              provedCount=$(traceCount gen-program-proved)
              compared="$alikeCount $provedCount"
              [ "$compared" = "$alike $proved" ] \
                || die "$arm" "n=$n: compared $compared, pinned $alike $proved"
              echo "$arm n=$n: $got thunks / calls / primop calls / bytes, $compared alike / proved comparisons"
            done
          done

          cells=${./tests-process-cells.nix}
          libSrc=$cleanLib
          for arm in rel-one-join rel-two-joins rel-chain; do
            for n in 64 128 256; do
              case $arm in
                rel-one-join) expect=$((n * 3)) ;;
                rel-two-joins) expect=$((n * 4)) ;;
                rel-chain) expect=$((n * 2)) ;;
              esac
              at "$arm" "$n" "$expect"
              echo "$arm n=$n: $thunks $calls $primops $bytes thunks / calls / primop calls / bytes"
            done
          done
          for n in 256 512 1024; do
            at agg-one-group "$n" "$n"
            echo "agg-one-group n=$n: $thunks $calls $primops $bytes thunks / calls / primop calls / bytes"
          done

          [ "$ran" = "69" ] || die runner "expected 69 evaluations, ran $ran"
          echo "tests-process: 15 cells, every exit read unpiped, every count read" > $out
        ''
        + ''
          cat "$out"
        ''
      );
    };
}
