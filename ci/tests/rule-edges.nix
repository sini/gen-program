# THE SOLVED MODEL'S EDGES — the answering half. The refusals are message cells in
# `ci/tests-error.nix`; these are what `ruleEdges` answers.
#
# ★ EVERY FIXTURE SOLVES FROM THE LABELLED DECLARATIONS THEMSELVES, handed to `program` unstripped,
# so each cell exercises the door that admits `label` as well as the export that reads it.
{
  genProgram,
  scope,
  identity,
  ...
}:
let
  solve =
    {
      declarations,
      frozen,
      complete ? true,
      prior ? null,
    }:
    genProgram.model {
      program = genProgram.program frozen declarations;
      interpretation = [ ];
      inherit complete prior;
    };

  edgesOf = args: genProgram.ruleEdges (solve args) args.declarations;

  # A conditional edge and an unlabelled conditional promotion over the same guard: the edge holds
  # while `snag:loom` is not derived.
  weave = [
    {
      head = "warp:loom";
      relata = [ "loom" ];
    }
    {
      head = "shed:heddle:reed";
      pos = [ "warp:loom" ];
      neg = [ "snag:loom" ];
      relata = [
        "heddle"
        "reed"
      ];
      label = "shed";
    }
    {
      head = "pick:loom:heddle";
      pos = [ "warp:loom" ];
      neg = [ "snag:loom" ];
      relata = [
        "loom"
        "heddle"
      ];
    }
  ];
  weaveFrozen = [
    "loom"
    "heddle"
    "reed"
  ];
  shedEdge = {
    from = "heddle";
    to = "reed";
    label = "shed";
  };

  on = edgesOf {
    declarations = weave;
    frozen = weaveFrozen;
  };
  # The OFF plant: the guard's negated membership becomes a fact, so the edge resolves off.
  off = edgesOf {
    declarations = weave ++ [
      {
        head = "snag:loom";
        relata = [ "loom" ];
      }
    ];
    frozen = weaveFrozen;
  };

  noModel = genProgram.ruleEdges (throw "no model was asked for") weave;

  # ── THE PROMOTED HEAD: a node over THREE labelled relata, under the weave's own guard ──
  # Edge or node is declared on the rule, never read off the relata count, so the fixture is n = 3
  # beside the corpus's n = 2 (gen-demo C5).
  tieHead = "tie:loom:heddle:reed";
  tieRelata = {
    warp = "loom";
    harness = "heddle";
    beater = "reed";
  };
  tie = {
    head = tieHead;
    pos = [ "warp:loom" ];
    neg = [ "snag:loom" ];
    relata = tieRelata;
    promote = "tie";
  };
  tieRecord = {
    identifier = tieHead;
    kind = "tie";
    relata = tieRelata;
    content = { };
    site = "gen-program.ruleEdges:${tieHead}";
  };
  # The mint's own edge rule: head -> relatum, labelled by role, in label order.
  tieEdges = [
    {
      from = tieHead;
      to = "reed";
      label = "beater";
    }
    {
      from = tieHead;
      to = "heddle";
      label = "harness";
    }
    {
      from = tieHead;
      to = "loom";
      label = "warp";
    }
  ];
  tieOn = edgesOf {
    declarations = weave ++ [ tie ];
    frozen = weaveFrozen;
  };
  tieOff = edgesOf {
    declarations = weave ++ [
      tie
      {
        head = "snag:loom";
        relata = [ "loom" ];
      }
    ];
    frozen = weaveFrozen;
  };
  tieNoModel = genProgram.ruleEdges (throw "no model was asked for") (weave ++ [ tie ]);

  # ── THE CALLER MINTS: the relata's emitters and the promoted records, one mint, pass 1 ──
  entity = identifier: kind: {
    pass = 0;
    inherit identifier kind;
    relata = { };
    content = { };
    site = "ci:${identifier}";
  };
  relataEmitters = [
    (entity "loom" "frame")
    (entity "heddle" "eye")
    (entity "reed" "comb")
  ];
  minted = scope.mintStrata { } (relataEmitters ++ map (p: p // { pass = 1; }) tieOn.promoted);
  idOf = n: minted.nodes.${n}.identity;
  labels = builtins.attrNames tieRelata;
  # ADR-0016 rulings 4 and 5: the identity keys are the relatum labels plus the node's own
  # identifier, and each relatum's VALUE is its minted identity.
  expectedIdentity = identity.hashIdentity "tie" ([ "identifier" ] ++ labels) (
    l: if l == "identifier" then tieHead else idOf tieRelata.${l}
  );
  # The discriminating arm: the same hash over the relata's IDENTIFIERS, the constructed identity
  # this construction exists to refuse.
  constructedIdentity = identity.hashIdentity "tie" ([ "identifier" ] ++ labels) (
    l: if l == "identifier" then tieHead else tieRelata.${l}
  );
  forces = v: (builtins.tryEval (builtins.deepSeq v true)).success;

  ab = [
    "a"
    "b"
  ];
  passOne = [
    {
      head = "r:a:b";
      relata = ab;
      label = "r";
    }
  ];
  passTwo = passOne ++ [
    {
      head = "r:b:c";
      pos = [ "r:a:b" ];
      relata = [
        "b"
        "c"
      ];
      label = "r";
    }
  ];
  staged = edgesOf {
    declarations = passTwo;
    frozen = [
      "a"
      "b"
      "c"
    ];
    prior = solve {
      declarations = passOne;
      frozen = ab;
      complete = false;
    };
  };

  dependency = name: builtins.substring 0 0 (builtins.toFile name name);
  warp = dependency "warp";
  weft = dependency "weft";
  contexts = builtins.getContext (warp + weft);
  contextualOrder = [
    [
      warp
      weft
    ]
    [
      weft
      warp
    ]
  ];
  acrossOrders =
    read: map (order: read (builtins.head order) (builtins.elemAt order 1)) contextualOrder;
  taggedEdge = receipt: {
    head = "contextual-edge";
    label = receipt + "thread";
    relata = [
      "heddle"
      "reed"
    ];
  };
  taggedKind = receipt: tie // { promote = receipt + "tie"; };
  contextual =
    declarations:
    edgesOf {
      frozen = weaveFrozen;
      declarations = weave ++ declarations;
    };
  contextualEndpoints =
    first: second:
    let
      declarations =
        map
          (receipt: {
            head = "edge";
            label = "shed";
            relata = [
              (receipt + "heddle")
              (receipt + "reed")
            ];
          })
          [
            first
            second
          ];
    in
    builtins.head (genProgram.ruleEdges (throw "the model is unread") declarations).candidates;
  contextualPromotionRelata =
    first: second:
    let
      declarations =
        map (receipt: tie // { relata = builtins.mapAttrs (_: relatum: receipt + relatum) tie.relata; })
          [
            first
            second
          ];
    in
    (genProgram.ruleEdges (throw "the model is unread") declarations).promotions;

in
{
  flake.tests.ruleEdges = {
    test-label-agreement-keeps-both-contexts = {
      expr = acrossOrders (
        first: second:
        map (e: builtins.getContext e.label) (
          builtins.filter (e: e.label == "thread")
            (contextual [
              (taggedEdge first)
              (taggedEdge second)
            ]).reached
        )
      );
      expected = [
        [ contexts ]
        [ contexts ]
      ];
    };
    test-kind-agreement-keeps-both-contexts = {
      expr = acrossOrders (
        first: second:
        map (p: builtins.getContext p.kind)
          (contextual [
            (taggedKind first)
            (taggedKind second)
          ]).promoted
      );
      expected = [
        [ contexts ]
        [ contexts ]
      ];
    };
    test-endpoint-agreement-keeps-both-contexts = {
      expr = acrossOrders (
        first: second:
        let
          edge = contextualEndpoints first second;
        in
        [
          (builtins.getContext edge.from)
          (builtins.getContext edge.to)
        ]
      );
      expected = [
        [
          contexts
          contexts
        ]
        [
          contexts
          contexts
        ]
      ];
    };
    test-promotion-relata-agreement-keeps-both-contexts = {
      expr = acrossOrders (
        first: second:
        map (p: builtins.mapAttrs (_: builtins.getContext) p.relata) (
          contextualPromotionRelata first second
        )
      );
      expected = builtins.genList (_: [ (builtins.mapAttrs (_: _: contexts) tie.relata) ]) 2;
    };
    test-declined-agreement-keeps-context-in-both-orders = {
      expr = acrossOrders (
        first: second:
        let
          rules = map (receipt: taggedEdge receipt // { pos = [ "blocked" ]; }) [
            first
            second
          ];
        in
        map (e: builtins.getContext e.label) (contextual rules).declined
      );
      expected = [
        [ contexts ]
        [ contexts ]
      ];
    };
    test-distinct-declined-heads-keep-contexts-when-their-edges-collapse = {
      expr = acrossOrders (
        first: second:
        let
          rules = [
            (
              taggedEdge first
              // {
                head = "first";
                pos = [ "blocked" ];
              }
            )
            (
              taggedEdge second
              // {
                head = "second";
                pos = [ "blocked" ];
              }
            )
          ];
        in
        map (e: builtins.getContext e.label) (contextual rules).declined
      );
      expected = [
        [ contexts ]
        [ contexts ]
      ];
    };
    test-reached-edge-with-context-still-excludes-the-same-declined-edge = {
      expr =
        (contextual [
          (taggedEdge warp // { head = "reached"; })
          (
            taggedEdge weft
            // {
              head = "declined";
              pos = [ "blocked" ];
            }
          )
        ]).declined;
      expected = [ ];
    };

    test-reached-is-the-included-labelled-edge = {
      expr = on.reached;
      expected = [ shedEdge ];
    };
    test-candidates-hold-every-labelled-edge = {
      expr = on.candidates;
      expected = [ shedEdge ];
    };

    # What separates an export that reads the verdict from one that ignores it.
    test-an-edge-resolved-off-is-absent-from-reached = {
      expr = off.reached;
      expected = [ ];
    };
    test-an-edge-resolved-off-stays-a-candidate = {
      expr = off.candidates;
      expected = [ shedEdge ];
    };

    # ── THE FALSE SET (ADR-0019 `declined`) ──
    # The off plant's edge is declined; the on arm declines nothing. `reached` and `declined`
    # partition the labelled edges.
    test-an-edge-resolved-off-is-declined = {
      expr = off.declined;
      expected = [ shedEdge ];
    };
    test-an-included-edge-is-not-declined = {
      expr = on.declined;
      expected = [ ];
    };
    # An edge is a property of the membership: with one head of it included it is reached and not
    # declined; with every head off it is declined once.
    test-an-edge-is-declined-only-when-every-head-is-off = {
      expr =
        map
          (
            g:
            let
              r = edgesOf {
                declarations = [
                  {
                    head = "r:a:b";
                    pos = [ "g" ];
                    relata = ab;
                    label = "r";
                  }
                  {
                    head = "s:a:b";
                    pos = [ "h" ];
                    relata = ab;
                    label = "r";
                  }
                ]
                ++ map (x: {
                  head = x;
                  relata = [ ];
                }) g;
                frozen = ab;
              };
            in
            {
              inherit (r) reached declined;
            }
          )
          [
            [ "g" ]
            [ ]
          ];
      expected = [
        {
          reached = [
            {
              from = "a";
              to = "b";
              label = "r";
            }
          ];
          declined = [ ];
        }
        {
          reached = [ ];
          declined = [
            {
              from = "a";
              to = "b";
              label = "r";
            }
          ];
        }
      ];
    };
    # A promoted head off declines no edge: its incident edges are the mint's, never `reached`'s.
    test-declined-holds-no-promotion-edge = {
      expr = tieOff.declined;
      expected = [ shedEdge ];
    };
    # The FALSE set reads the model, as `reached` does.
    test-control-declined-forces-the-model = {
      expr = forces noModel.declined;
      expected = false;
    };

    # `candidates` is the declared edge set, complete at registration, and never forces the model.
    # The same throw under `reached` is the arm that shows the probe can fail.
    test-candidates-never-force-the-model = {
      expr = forces noModel.candidates;
      expected = true;
    };
    test-control-reached-forces-the-model = {
      expr = forces noModel.reached;
      expected = false;
    };

    # An explicit `null` is the omission: no candidate and no reached edge.
    test-an-explicit-null-label-is-no-edge = {
      expr = edgesOf {
        declarations = [
          {
            head = "r:a:b";
            relata = ab;
            label = null;
          }
        ];
        frozen = ab;
      };
      expected = {
        candidates = [ ];
        reached = [ ];
        declined = [ ];
        promotions = [ ];
        promoted = [ ];
      };
    };

    # Keyed by head: two rules for one membership naming one edge are one edge, never two.
    test-agreeing-declarations-of-one-head-collapse = {
      expr = edgesOf {
        declarations = [
          {
            head = "r:a:b";
            relata = ab;
            label = "r";
          }
          {
            head = "r:a:b";
            pos = [ "f" ];
            relata = ab;
            label = "r";
          }
          {
            head = "f";
            relata = [ ];
          }
        ];
        frozen = ab;
      };
      expected = {
        candidates = [
          {
            from = "a";
            to = "b";
            label = "r";
          }
        ];
        reached = [
          {
            from = "a";
            to = "b";
            label = "r";
          }
        ];
        declined = [ ];
        promotions = [ ];
        promoted = [ ];
      };
    };

    # A mid-sequence pass refuses (message cell); the pass that closes the relation, handed the
    # cumulative declarations, returns the earlier pass's edge beside its own.
    test-the-closing-pass-returns-every-pass-edge = {
      expr = staged.reached;
      expected = [
        {
          from = "a";
          to = "b";
          label = "r";
        }
        {
          from = "b";
          to = "c";
          label = "r";
        }
      ];
    };

    # ── PROMOTION ──
    # Binary control: promote-free input publishes no promotion, so `candidates` and `reached` above
    # are the whole answer.
    test-promote-free-input-promotes-nothing = {
      expr =
        map
          (r: [
            r.promotions
            r.promoted
          ])
          [
            on
            off
            staged
          ];
      expected = builtins.genList (_: [
        [ ]
        [ ]
      ]) 3;
    };
    # A promotion record is the mint's emitter minus `pass`, and it carries NO identity: a promotion
    # record is not a node. Model-free, as `candidates` is.
    test-promotions-are-the-records-and-never-force-the-model = {
      expr = builtins.deepSeq tieNoModel.promotions tieNoModel.promotions;
      expected = [ tieRecord ];
    };
    test-a-promotion-record-carries-no-identity = {
      expr = map builtins.attrNames tieNoModel.promotions;
      expected = [
        [
          "content"
          "identifier"
          "kind"
          "relata"
          "site"
        ]
      ];
    };
    test-promoted-is-the-included-promotion = {
      expr = tieOn.promoted;
      expected = [ tieRecord ];
    };
    # What separates an export that reads the verdict from one that ignores it.
    test-a-promotion-resolved-off-is-absent-from-promoted = {
      expr = tieOff.promoted;
      expected = [ ];
    };
    test-a-promotion-resolved-off-stays-a-promotion = {
      expr = tieOff.promotions;
      expected = [ tieRecord ];
    };
    # `candidates` is the declared edge set: the promotion's incident edges beside the labelled edge,
    # whatever the head resolves to. `reached` keeps the labelled edge only; the node's edges are the
    # mint's.
    test-candidates-hold-the-promotion-incident-edges = {
      expr = [
        tieOn.candidates
        tieOff.candidates
        tieNoModel.candidates
      ];
      expected = builtins.genList (_: [ shedEdge ] ++ tieEdges) 3;
    };
    test-reached-holds-no-promotion-edge = {
      expr = tieOn.reached;
      expected = [ shedEdge ];
    };
    # The node is the mint's: its identity is `hashIdentity` over the relata's MINTED identities,
    # and its incident edges are exactly the head's candidate edges.
    test-the-minted-promotion-has-the-mint-identity = {
      expr = minted.nodes.${tieHead}.identity;
      expected = expectedIdentity;
    };
    test-control-an-identity-over-identifiers-differs = {
      expr = constructedIdentity == expectedIdentity;
      expected = false;
    };
    test-the-minted-promotion-edges-are-its-candidate-edges = {
      expr = builtins.filter (e: e.from == tieHead) minted.edges;
      expected = tieEdges;
    };

    test-no-labelled-declaration-reads-no-edge-at-a-growing-relation = {
      expr =
        (edgesOf {
          declarations = [
            {
              head = "r:a:b";
              relata = ab;
            }
          ];
          frozen = ab;
          complete = false;
        }).reached;
      expected = [ ];
    };
  };
}
