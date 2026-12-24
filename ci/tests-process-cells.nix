# THE PER-PROCESS CELLS — a policy body of n admitted clauses, constructed and forced deep. The
# verdict is a process exit and the evaluator's statistics, read by `tests-process.nix` (one
# fixture per process).
#
# Sources arrive as ARGUMENTS rather than through `fetchTree`, and every dependency is rebuilt from
# its own `lib/` with explicit arguments, as gen-bind's process cells are.
{
  arm,
  libSrc,
  genPreludeSrc,
  genAlgebraSrc,
  genGraphSrc,
  genIdentitySrc,
  genScopeSrc,
  # The clause count, as a string (`--argstr`).
  n ? "0",
}:
let
  prelude = import "${genPreludeSrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  identity = import "${genIdentitySrc}/lib";
  scope = import "${genScopeSrc}/lib" {
    inherit
      algebra
      graph
      identity
      prelude
      ;
  };
  genProgram = import libSrc {
    inherit
      prelude
      scope
      algebra
      identity
      ;
  };
  t = (algebra.term identity.hashIdentity).term;

  size = builtins.fromJSON n;
  # Clause i: a guarded member whose payload concatenates a literal and a covered context read, so
  # each clause takes the walk's whole success path (skeleton, `when`, payload term, mint).
  clause = i: {
    ctor = "member";
    kind = "tuck${toString i}";
    when = t.has "thimble";
    payload.description = t.concat [
      (t.lit "tuck-${toString i}")
      (t.readCtx "thimble" [ ])
    ];
  };
  admitted =
    let
      r = genProgram.body {
        name = "cell";
        declared = [ "thimble" ];
        clauses = builtins.genList clause size;
      };
    in
    builtins.deepSeq r (r.refused or false);
in
{
  # `false`: the body is admitted, not refused.
  body-admitted = admitted;
}
.${arm}
