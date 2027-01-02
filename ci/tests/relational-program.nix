# Tests for `genProgram.relationalProgram` and `genProgram.aggregate`:
#   - Pure finite-domain relational grounding via `builtins.genericClosure`
#   - Declared-relation `prior` freeze & aggregate-relation protection (no back-edges)
#   - 3-valued `count`, `sum`, `min`, `max` with signed bounds & data-only `comparison`
#   - Refusal doors (out-of-domain constants, unbound head/neg vars, duplicate rules, wrong arity,
#     misspelt relations, undeclared groups, unknown atoms, floats, missing group bounds)
#   - 256-rule 3-entity parity sweep against Cartesian grounding
{
  genProgram,
  prelude,
  T,
  ...
}:
let
  V = v: { var = v; };
  L = rel: args: {
    inherit rel;
    args = map V args;
  };
  refused = expr: !(builtins.tryEval (builtins.deepSeq expr expr)).success;
  tv =
    m: a:
    let
      r = m.resolve a;
    in
    if r.flag == "U" then
      "U"
    else if r.included then
      "T"
    else
      "F";

  # Base 2-entity domain `{ s = [ "s0" "s1" ]; }` with `onlyS0 = [ [ "s0" ] ]`.
  base = {
    domains = {
      s = [
        "s0"
        "s1"
      ];
    };
    facts = {
      onlyS0 = {
        signature = [ "s" ];
        tuples = [ [ "s0" ] ];
      };
    };
    complete = true;
    prior = null;
  };

  pq = genProgram.relationalProgram (
    base
    // {
      relations = {
        p = [ "s" ];
        q = [ "s" ];
      };
      rules = [
        {
          name = "p0";
          head = L "p" [ "x" ];
          pos = [ (L "onlyS0" [ "x" ]) ];
        }
        {
          name = "q";
          head = L "q" [ "x" ];
          pos = [ (L "p" [ "x" ]) ];
        }
      ];
    }
  );

  aggQ = genProgram.aggregate {
    source = pq;
    groups = [ "g" ];
    tuples = [
      {
        group = "g";
        member = "s0";
        rel = "q";
        args = [ "s0" ];
        value = 1;
      }
      {
        group = "g";
        member = "s1";
        rel = "q";
        args = [ "s1" ];
        value = 1;
      }
    ];
    comparison = {
      measure = "sum";
      op = ">";
      bound = 1;
    };
  };

  # 3-entity cycle for the 256-rule parity sweep (`N_sweep`)
  r3Domains = {
    s = [
      "s0"
      "s1"
      "s2"
    ];
  };
  r3Facts = {
    onlyS0 = {
      signature = [ "s" ];
      tuples = [ [ "s0" ] ];
    };
    edge = {
      signature = [
        "s"
        "s"
      ];
      tuples = [
        [
          "s0"
          "s1"
        ]
        [
          "s1"
          "s2"
        ]
        [
          "s2"
          "s0"
        ]
      ];
    };
  };
  pool = [
    {
      name = "1";
      head = L "p" [ "x" ];
      pos = [ (L "onlyS0" [ "x" ]) ];
    }
    {
      name = "2";
      head = L "p" [ "y" ];
      pos = [
        (L "edge" [
          "x"
          "y"
        ])
        (L "p" [ "x" ])
      ];
      neg = [ (L "q" [ "x" ]) ];
    }
    {
      name = "3";
      head = L "q" [ "x" ];
      pos = [
        (L "edge" [
          "x"
          "y"
        ])
      ];
      neg = [ (L "q" [ "y" ]) ];
    }
    {
      name = "4";
      head = L "r" [
        "x"
        "y"
      ];
      pos = [
        (L "p" [ "x" ])
        (L "q" [ "y" ])
      ];
    }
    {
      name = "5";
      head = L "q" [ "x" ];
      pos = [
        (L "r" [
          "x"
          "x"
        ])
      ];
    }
    {
      name = "6";
      head = L "p" [ "x" ];
      pos = [ (L "q" [ "x" ]) ];
      neg = [ (L "p" [ "x" ]) ];
    }
    {
      name = "7";
      head = L "r" [
        "x"
        "y"
      ];
      pos = [
        (L "r" [
          "y"
          "x"
        ])
      ];
    }
    {
      name = "8";
      head = L "q" [ "y" ];
      pos = [
        (L "edge" [
          "x"
          "y"
        ])
        (L "p" [ "x" ])
      ];
      neg = [
        (L "r" [
          "x"
          "y"
        ])
      ];
    }
  ];
  bit =
    n: i:
    builtins.bitAnd (
      n
      / (builtins.elemAt [
        1
        2
        4
        8
        16
        32
        64
        128
      ] i)
    ) 1 == 1;
  r3Ids = r3Domains.s;
  r3Atoms =
    map (i: rawAtom "p" [ i ]) r3Ids
    ++ map (i: rawAtom "q" [ i ]) r3Ids
    ++ builtins.concatMap (
      i:
      map (
        j:
        rawAtom "r" [
          i
          j
        ]
      ) r3Ids
    ) r3Ids;

  rawAtom = rel: ids: builtins.toJSON ([ ("s:" + rel) ] ++ ids);

  # Full Cartesian reference grounding for `r3Domains` (independent oracle for `N_sweep`)
  fullGround =
    rulesSubset:
    let
      allSubsts =
        vars:
        builtins.foldl' (envs: v: builtins.concatMap (env: map (id: env // { ${v} = id; }) r3Ids) envs) [
          { }
        ] vars;
      varsOf =
        r:
        prelude.unique (
          map (a: a.var) (
            r.head.args ++ builtins.concatMap (l: l.args) r.pos ++ builtins.concatMap (l: l.args) (r.neg or [ ])
          )
        );
      litHoldsFact =
        env: l:
        let
          tup = map (a: env.${a.var}) l.args;
        in
        if r3Facts ? ${l.rel} then builtins.elem tup r3Facts.${l.rel}.tuples else true;
      groundR =
        r:
        builtins.concatMap (
          env:
          if !builtins.all (litHoldsFact env) r.pos then
            [ ]
          else
            [
              {
                head = rawAtom r.head.rel (map (a: env.${a.var}) r.head.args);
                pos = map (l: rawAtom l.rel (map (a: env.${a.var}) l.args)) r.pos;
                neg = map (l: rawAtom l.rel (map (a: env.${a.var}) l.args)) (r.neg or [ ]);
                relata = prelude.unique (map (v: env.${v}) (varsOf r));
              }
            ]
        ) (allSubsts (varsOf r));
      factDecls = builtins.concatMap (
        rel:
        map (t: {
          head = rawAtom rel t;
          relata = prelude.unique t;
        }) r3Facts.${rel}.tuples
      ) (builtins.attrNames r3Facts);
      decls = factDecls ++ builtins.concatMap groundR rulesSubset;
      prog = genProgram.program r3Ids decls;
      mdl = genProgram.model {
        program = prog;
        interpretation = [ ];
        complete = true;
        prior = null;
      };
    in
    {
      v = map (tv mdl) r3Atoms;
      o = mdl.adjudication.outcome;
    };

  runPruned =
    rulesSubset:
    let
      res = genProgram.relationalProgram {
        domains = r3Domains;
        facts = r3Facts;
        relations = {
          p = [ "s" ];
          q = [ "s" ];
          r = [
            "s"
            "s"
          ];
        };
        rules = rulesSubset;
        complete = true;
        prior = null;
      };
    in
    {
      v = map (tv res.model) r3Atoms;
      o = res.model.adjudication.outcome;
    };

  sweepMismatches = builtins.filter (
    n:
    let
      rs = map (i: builtins.elemAt pool i) (builtins.filter (bit n) (builtins.genList (i: i) 8));
    in
    runPruned rs != fullGround rs
  ) (builtins.genList (i: i) 256);
in
{
  flake.tests.relational-program = {
    # A_control_no_downstream: pruned `q(s1)` is false, count = 1, comparison = "false"
    test-A-control-no-downstream = {
      expr = {
        q_s1 = tv pq.model (pq.atom "q" [ "s1" ]);
        count = aggQ.groups.g.count;
        decision = aggQ.groups.g.decision;
      };
      expected = {
        q_s1 = "F";
        count = 1;
        decision = "false";
      };
    };

    # A_backedge: downstream declaration targeting prior declared relation `p` is refused
    test-A-backedge-refused = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            prior = pq;
            relations = {
              later = [ "s" ];
            };
            rules = [ ];
            extraDeclarations = [
              (genProgram.declaration { } [ "s1" ] (pq.atom "p" [ "s1" ]))
            ];
          }
        )
      );
      expected = true;
    };

    # B_downstream_overrides_aggregate: aggregate output relation in `facts` cannot be targeted
    test-B-downstream-overrides-aggregate-refused = {
      expr = refused (
        genProgram.relationalProgram {
          domains = base.domains // {
            g = [ "g" ];
          };
          facts = base.facts // {
            over = {
              signature = [ "g" ];
              tuples = if aggQ.groups.g.decision == "true" then [ [ "g" ] ] else [ ];
            };
          };
          prior = pq;
          relations = {
            later = [ "g" ];
          };
          rules = [ ];
          extraDeclarations = [
            (genProgram.declaration { } [ "g" ] (pq.atom "over" [ "g" ]))
          ];
          complete = true;
        }
      );
      expected = true;
    };

    # G_plain_head: plain `extraDeclarations` with `relata = []` is admitted
    test-G-plain-head = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
              extraDeclarations = [ (genProgram.declaration { } [ ] "reserve") ];
            }
          );
        in
        tv r.model "reserve";
      expected = "T";
    };

    # M_declined_edges: declaredCandidates vs reached vs declined vs pruned-for-want-of-support
    test-M-declined-edges = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              facts = base.facts // {
                allS = {
                  signature = [ "s" ];
                  tuples = [
                    [ "s0" ]
                    [ "s1" ]
                  ];
                };
                neq = {
                  signature = [
                    "s"
                    "s"
                  ];
                  tuples = [
                    [
                      "s0"
                      "s1"
                    ]
                    [
                      "s1"
                      "s0"
                    ]
                  ];
                };
              };
              relations = {
                p = [ "s" ];
                e = [
                  "s"
                  "s"
                ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
                {
                  name = "e";
                  head =
                    (L "e" [
                      "x"
                      "y"
                    ])
                    // {
                      label = "e";
                    };
                  pos = [
                    (L "p" [ "x" ])
                    (L "allS" [ "y" ])
                    (L "neq" [
                      "x"
                      "y"
                    ])
                  ];
                }
              ];
            }
          );
          edges = genProgram.ruleEdges r.model r.declarations;
        in
        {
          candidateCount = builtins.length r.declaredCandidates;
          reached = map (x: "${x.from}>${x.to}") edges.reached;
          declined = map (x: "${x.from}>${x.to}") edges.declined;
        };
      expected = {
        candidateCount = 1;
        reached = [ "s0>s1" ];
        declined = [ ];
      };
    };

    # N_sweep: 256-rule 3-entity parity check against full Cartesian grounding
    test-N-sweep-256-parity = {
      expr = sweepMismatches;
      expected = [ ];
    };

    # Empty domain works cleanly with 0 rules
    test-empty-domain = {
      expr =
        let
          r = genProgram.relationalProgram {
            domains = {
              s = [ ];
            };
            facts = {
              inS = {
                signature = [ "s" ];
                tuples = [ ];
              };
            };
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "p";
                head = L "p" [ "x" ];
                pos = [ (L "inS" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        builtins.length r.declarations;
      expected = 0;
    };

    # Opaque relation keys: dotted string vs tagged attrset never collide
    test-opaque-relation-keys-disjoint = {
      expr =
        let
          tagRel = {
            tag = "kind";
            kind = "a.b";
          };
          r = genProgram.relationalProgram {
            domains = {
              s = [ "s0" ];
            };
            facts = [
              {
                relation = tagRel;
                signature = [ "s" ];
                tuples = [ [ "s0" ] ];
              }
            ];
            relations = {
              "a.b" = [ "s" ];
            };
            rules = [
              {
                name = "copy";
                head = L "a.b" [ "x" ];
                pos = [ (L tagRel [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        tv r.model (r.atom "a.b" [ "s0" ]);
      expected = "T";
    };

    # Signed/partial/negative aggregate bounds + undefined straddling
    test-signed-partial-negative-aggregate = {
      expr =
        let
          r = genProgram.relationalProgram {
            domains = {
              s = [
                "s0"
                "s1"
                "s2"
              ];
            };
            facts = {
              allS = {
                signature = [ "s" ];
                tuples = [
                  [ "s0" ]
                  [ "s1" ]
                  [ "s2" ]
                ];
              };
            };
            relations = {
              a = [ "s" ];
              b = [ "s" ];
            };
            rules = [
              {
                name = "a";
                head = L "a" [ "x" ];
                pos = [ (L "allS" [ "x" ]) ];
                neg = [ (L "b" [ "x" ]) ];
              }
              {
                name = "b";
                head = L "b" [ "x" ];
                pos = [ (L "allS" [ "x" ]) ];
                neg = [ (L "a" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
          agg = genProgram.aggregate {
            source = r;
            groups = [ "g" ];
            tuples = [
              {
                group = "g";
                member = "s0";
                rel = "a";
                args = [ "s0" ];
                value = -5;
              }
              {
                group = "g";
                member = "s1";
                rel = "a";
                args = [ "s1" ];
                value = 3;
              }
            ];
            comparison = {
              measure = "sum";
              op = "<=";
              bound = 4;
            };
          };
        in
        {
          inherit (agg.groups.g) status sumBounds decision;
        };
      expected = {
        status = "undefined";
        sumBounds = {
          min = -5;
          max = 3;
          monotone = false;
        };
        decision = "true";
      };
    };

    # Refusal cells (catchable)
    test-refuse-undeclared-group = {
      expr = refused (
        genProgram.aggregate {
          source = pq;
          groups = [ "g" ];
          tuples = [
            {
              group = "gg";
              member = "s0";
              rel = "q";
              args = [ "s0" ];
              value = 1;
            }
          ];
        }
      );
      expected = true;
    };

    test-refuse-unknown-atom = {
      expr = refused (
        genProgram.aggregate {
          source = pq;
          groups = [ "g" ];
          tuples = [
            {
              group = "g";
              member = "s0";
              atom = pq.atom "qq" [ "s0" ];
              value = 1;
            }
          ];
        }
      );
      expected = true;
    };

    test-refuse-float-weight = {
      expr = refused (
        genProgram.aggregate {
          source = pq;
          groups = [ "g" ];
          tuples = [
            {
              group = "g";
              member = "s0";
              rel = "q";
              args = [ "s0" ];
              value = 0.5;
            }
          ];
        }
      );
      expected = true;
    };

    test-refuse-missing-group-bound = {
      expr = refused (
        genProgram.aggregate {
          source = pq;
          groups = [
            "g"
            "h"
          ];
          tuples = [
            {
              group = "g";
              member = "s0";
              rel = "q";
              args = [ "s0" ];
              value = 1;
            }
          ];
          comparison = {
            measure = "count";
            op = ">";
            bound = {
              g = 0;
            };
          };
        }
      );
      expected = true;
    };

    test-refuse-out-of-domain-constant = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "bad";
                head = L "p" [ "x" ];
                pos = [
                  {
                    rel = "onlyS0";
                    args = [ { id = "s99"; } ];
                  }
                ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    test-refuse-unbound-head-var = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [
                "s"
                "s"
              ];
            };
            rules = [
              {
                name = "bad";
                head = L "p" [
                  "x"
                  "y"
                ];
                pos = [ (L "onlyS0" [ "x" ]) ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    test-refuse-unbound-neg-var = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
              q = [ "s" ];
            };
            rules = [
              {
                name = "bad";
                head = L "p" [ "x" ];
                pos = [ (L "onlyS0" [ "x" ]) ];
                neg = [ (L "q" [ "y" ]) ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    test-refuse-duplicate-rule = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "p1";
                head = L "p" [ "x" ];
                pos = [ (L "onlyS0" [ "x" ]) ];
              }
              {
                name = "p2";
                head = L "p" [ "x" ];
                pos = [ (L "onlyS0" [ "x" ]) ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    test-refuse-wrong-arity = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "bad";
                head = L "p" [
                  "x"
                  "y"
                ];
                pos = [ (L "onlyS0" [ "x" ]) ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    test-refuse-misspelt-relation = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "bad";
                head = L "p" [ "x" ];
                pos = [ (L "onlyS0_typo" [ "x" ]) ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    test-refuse-ambiguous-tuple-both-atom-and-rel-args = {
      expr = refused (
        genProgram.aggregate {
          source = pq;
          groups = [ "g" ];
          tuples = [
            {
              group = "g";
              member = "s0";
              atom = pq.atom "qq" [ "s0" ];
              rel = "q";
              args = [ "s0" ];
              value = 1;
            }
          ];
        }
      );
      expected = true;
    };

    test-refuse-malformed-atom-string-no-fromJSON = {
      expr = refused (
        genProgram.aggregate {
          source = pq;
          groups = [ "g" ];
          tuples = [
            {
              group = "g";
              member = "s0";
              atom = "{malformed-json";
              value = 1;
            }
          ];
        }
      );
      expected = true;
    };

    test-refuse-prior-fact-redeclaration = {
      expr = refused (
        genProgram.relationalProgram {
          domains = base.domains;
          facts = {
            p = {
              signature = [ "s" ];
              tuples = [ [ "s1" ] ];
            };
          };
          prior = pq;
          relations = {
            later = [ "s" ];
          };
          rules = [ ];
          complete = true;
        }
      );
      expected = true;
    };

    test-later-relationalProgram-reads-prior-relation = {
      expr =
        let
          r2 = genProgram.relationalProgram {
            domains = base.domains;
            facts = { };
            prior = pq;
            relations = {
              warn = [ "s" ];
            };
            rules = [
              {
                name = "warn";
                head = L "warn" [ "x" ];
                pos = [ (L "q" [ "x" ]) ];
              }
            ];
            complete = true;
          };
        in
        {
          warn_s0 = tv r2.model (r2.atom "warn" [ "s0" ]);
          warn_s1 = tv r2.model (r2.atom "warn" [ "s1" ]);
        };
      expected = {
        warn_s0 = "T";
        warn_s1 = "F";
      };
    };

    # Finding 1: carried `undefined` and carried `true` in `interpretation` read positively
    test-carried-undefined-and-true-read-positively = {
      expr =
        let
          r = genProgram.relationalProgram {
            domains = {
              g = [
                "g0"
                "g1"
                "g2"
              ];
            };
            facts = { };
            relations = {
              over = [ "g" ];
              reject = [ "g" ];
            };
            interpretation = [
              {
                rel = "over";
                args = [ "g0" ];
                verdict = "undefined";
              }
              {
                rel = "over";
                args = [ "g1" ];
                verdict = "true";
              }
              {
                rel = "over";
                args = [ "g2" ];
                verdict = "false";
              }
            ];
            rules = [
              {
                name = "rej";
                head = L "reject" [ "x" ];
                pos = [ (L "over" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          g0 = tv r.model (r.atom "reject" [ "g0" ]);
          g1 = tv r.model (r.atom "reject" [ "g1" ]);
          g2 = tv r.model (r.atom "reject" [ "g2" ]);
        };
      expected = {
        g0 = "U";
        g1 = "T";
        g2 = "F";
      };
    };

    # Finding 1 oracle: 64 carried-atom programs (with `over(x)` carried true/undefined and read
    # positively by downstream rules) compared against full Cartesian grounding.
    test-carried-atom-positive-read-parity-64 = {
      expr =
        let
          gIds = [
            "g0"
            "g1"
            "g2"
          ];
          gFacts = {
            edge = {
              signature = [
                "g"
                "g"
              ];
              tuples = [
                [
                  "g0"
                  "g1"
                ]
                [
                  "g1"
                  "g2"
                ]
              ];
            };
          };
          gPool = [
            {
              name = "c1";
              head = L "reject" [ "x" ];
              pos = [ (L "over" [ "x" ]) ];
            }
            {
              name = "c2";
              head = L "reject" [ "y" ];
              pos = [
                (L "edge" [
                  "x"
                  "y"
                ])
                (L "reject" [ "x" ])
              ];
            }
            {
              name = "c3";
              head = L "alt" [ "x" ];
              pos = [
                (L "edge" [
                  "x"
                  "y"
                ])
              ];
              neg = [ (L "over" [ "y" ]) ];
            }
            {
              name = "c4";
              head = L "alt" [ "x" ];
              pos = [ (L "reject" [ "x" ]) ];
            }
            {
              name = "c5";
              head = L "over" [ "x" ];
              pos = [ (L "alt" [ "x" ]) ];
              neg = [ (L "over" [ "x" ]) ];
            }
            {
              name = "c6";
              head = L "reject" [ "x" ];
              pos = [ (L "alt" [ "x" ]) ];
            }
          ];
          bits6 = [
            1
            2
            4
            8
            16
            32
          ];
          hasBit = n: i: builtins.bitAnd (n / (builtins.elemAt bits6 i)) 1 == 1;
          gAtoms =
            map (i: rawAtom "over" [ i ]) gIds
            ++ map (i: rawAtom "reject" [ i ]) gIds
            ++ map (i: rawAtom "alt" [ i ]) gIds;
          interp = [
            {
              rel = "over";
              args = [ "g0" ];
              verdict = "undefined";
            }
            {
              rel = "over";
              args = [ "g1" ];
              verdict = "true";
            }
          ];
          interpAtoms = map (it: {
            atom = rawAtom it.rel it.args;
            inherit (it) verdict;
          }) interp;
          allSubsets = builtins.genList (n: n) 64;
          mismatches = builtins.filter (
            n:
            let
              rs = map (i: builtins.elemAt gPool i) (builtins.filter (hasBit n) (builtins.genList (i: i) 6));
              pruned = genProgram.relationalProgram {
                domains = {
                  g = gIds;
                };
                facts = gFacts;
                relations = {
                  over = [ "g" ];
                  reject = [ "g" ];
                  alt = [ "g" ];
                };
                rules = rs;
                interpretation = interp;
                complete = true;
                prior = null;
              };
              allSubsts =
                vars:
                builtins.foldl' (envs: v: builtins.concatMap (env: map (id: env // { ${v} = id; }) gIds) envs) [
                  { }
                ] vars;
              varsOf =
                r:
                prelude.unique (
                  map (a: a.var) (
                    r.head.args ++ builtins.concatMap (l: l.args) r.pos ++ builtins.concatMap (l: l.args) (r.neg or [ ])
                  )
                );
              factHolds =
                env: l:
                if gFacts ? ${l.rel} then
                  builtins.elem (map (a: env.${a.var}) l.args) gFacts.${l.rel}.tuples
                else
                  true;
              fullDecls =
                map (t: {
                  head = rawAtom "edge" t;
                  relata = prelude.unique t;
                }) gFacts.edge.tuples
                ++ builtins.concatMap (
                  r:
                  builtins.concatMap (
                    env:
                    if !builtins.all (factHolds env) r.pos then
                      [ ]
                    else
                      [
                        {
                          head = rawAtom r.head.rel (map (a: env.${a.var}) r.head.args);
                          pos = map (l: rawAtom l.rel (map (a: env.${a.var}) l.args)) r.pos;
                          neg = map (l: rawAtom l.rel (map (a: env.${a.var}) l.args)) (r.neg or [ ]);
                          relata = map (a: env.${a.var}) r.head.args;
                        }
                      ]
                  ) (allSubsts (varsOf r))
                ) rs;
              fullMdl = genProgram.model {
                program = genProgram.program gIds fullDecls;
                interpretation = interpAtoms;
                complete = true;
                prior = null;
              };
            in
            map (tv pruned.model) gAtoms != map (tv fullMdl) gAtoms
            || pruned.model.adjudication.outcome != fullMdl.adjudication.outcome
          ) allSubsets;
          positiveReadCount = builtins.length (builtins.filter (n: hasBit n 0) allSubsets);
        in
        {
          inherit mismatches positiveReadCount;
        };
      expected = {
        mismatches = [ ];
        positiveReadCount = 32;
      };
    };

    # Finding 2: `extraDeclarations` head read positively by downstream rule
    test-extra-declaration-read-positively = {
      expr =
        let
          r = genProgram.relationalProgram {
            domains = base.domains;
            facts = { };
            relations = {
              extra = [ "s" ];
              follower = [ "s" ];
            };
            extraDeclarations = [
              {
                rel = "extra";
                args = [ "s0" ];
              }
            ];
            rules = [
              {
                name = "f";
                head = L "follower" [ "x" ];
                pos = [ (L "extra" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          f_s0 = tv r.model (r.atom "follower" [ "s0" ]);
          f_s1 = tv r.model (r.atom "follower" [ "s1" ]);
        };
      expected = {
        f_s0 = "T";
        f_s1 = "F";
      };
    };

    # Finding 4: freeze holes closed (interpretation, relata=[], extra relata)
    test-refuse-freeze-hole-interpretation-rel = {
      expr = refused (
        genProgram.relationalProgram {
          domains = base.domains;
          facts = { };
          prior = pq;
          relations = {
            later = [ "s" ];
          };
          interpretation = [
            {
              rel = "q";
              args = [ "s1" ];
              verdict = "true";
            }
          ];
          rules = [ ];
          complete = true;
        }
      );
      expected = true;
    };

    test-refuse-freeze-hole-interpretation-atom = {
      expr = refused (
        genProgram.relationalProgram {
          domains = base.domains;
          facts = { };
          prior = pq;
          relations = {
            later = [ "s" ];
          };
          interpretation = [
            {
              atom = pq.atom "q" [ "s1" ];
              verdict = "true";
            }
          ];
          rules = [ ];
          complete = true;
        }
      );
      expected = true;
    };

    test-refuse-freeze-hole-empty-relata = {
      expr = refused (
        genProgram.relationalProgram {
          domains = base.domains;
          facts = { };
          prior = pq;
          relations = {
            later = [ "s" ];
          };
          extraDeclarations = [ (genProgram.declaration { } [ ] (pq.atom "q" [ "s1" ])) ];
          rules = [ ];
          complete = true;
        }
      );
      expected = true;
    };

    test-refuse-freeze-hole-extra-relata = {
      expr = refused (
        genProgram.relationalProgram {
          domains = base.domains;
          facts = { };
          prior = pq;
          relations = {
            later = [ "s" ];
          };
          extraDeclarations = [
            (genProgram.declaration { } [
              "s0"
              "s1"
            ] (pq.atom "q" [ "s1" ]))
          ];
          rules = [ ];
          complete = true;
        }
      );
      expected = true;
    };

    # Finding 5: `e(x, x) :- link(x, y)` gives self-edge `s0>s0`, not `s0>s1`
    test-labelled-self-edge-relata = {
      expr =
        let
          r = genProgram.relationalProgram {
            domains = base.domains;
            facts = {
              link = {
                signature = [
                  "s"
                  "s"
                ];
                tuples = [
                  [
                    "s0"
                    "s1"
                  ]
                ];
              };
            };
            relations = {
              e = [
                "s"
                "s"
              ];
            };
            rules = [
              {
                name = "self";
                head =
                  (L "e" [
                    "x"
                    "x"
                  ])
                  // {
                    label = "self";
                  };
                pos = [
                  (L "link" [
                    "x"
                    "y"
                  ])
                ];
              }
            ];
            complete = true;
            prior = null;
          };
          edges = genProgram.ruleEdges r.model r.declarations;
        in
        map (x: "${x.from}>${x.to}") edges.reached;
      expected = [ "s0>s0" ];
    };

    # Finding 6: join of two fact relations through a derived relation (no Cartesian product)
    test-join-two-facts-through-derived-linear = {
      expr =
        let
          ids = builtins.genList (i: "s" + toString i) 256;
          edges = builtins.genList (i: [
            (builtins.elemAt ids i)
            (builtins.elemAt ids (builtins.bitAnd (i + 1) 255))
          ]) 256;
          r = genProgram.relationalProgram {
            domains = {
              s = ids;
            };
            facts = {
              f1 = {
                signature = [ "s" ];
                tuples = map (id: [ id ]) ids;
              };
              f2 = {
                signature = [ "s" ];
                tuples = map (id: [ id ]) ids;
              };
              link = {
                signature = [
                  "s"
                  "s"
                ];
                tuples = edges;
              };
            };
            relations = {
              d = [
                "s"
                "s"
              ];
              out = [
                "s"
                "s"
              ];
            };
            rules = [
              {
                name = "d";
                head = L "d" [
                  "x"
                  "y"
                ];
                pos = [
                  (L "link" [
                    "x"
                    "y"
                  ])
                ];
              }
              {
                name = "join";
                head = L "out" [
                  "x"
                  "y"
                ];
                pos = [
                  (L "f1" [ "x" ])
                  (L "d" [
                    "x"
                    "y"
                  ])
                  (L "f2" [ "y" ])
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        builtins.length r.declarations;
      expected = 1280;
    };

    # Finding 7: unknown rule field (`neg_typo`), wrong input types, and `min`/`max` under uncertainty
    test-refuse-unknown-rule-field = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "typo";
                head = L "p" [ "x" ];
                pos = [ (L "onlyS0" [ "x" ]) ];
                neg_typo = [ (L "p" [ "x" ]) ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    test-refuse-non-list-rules-catchably = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            rules = "not-a-list";
          }
        )
      );
      expected = true;
    };

    # `min` comparison when group is `undefined` returns `"undefined"` (not a throw)
    test-min-comparison-when-undefined = {
      expr =
        let
          r = genProgram.relationalProgram {
            domains = {
              s = [ "s0" ];
            };
            facts = {
              allS = {
                signature = [ "s" ];
                tuples = [ [ "s0" ] ];
              };
            };
            relations = {
              a = [ "s" ];
              b = [ "s" ];
            };
            rules = [
              {
                name = "a";
                head = L "a" [ "x" ];
                pos = [ (L "allS" [ "x" ]) ];
                neg = [ (L "b" [ "x" ]) ];
              }
              {
                name = "b";
                head = L "b" [ "x" ];
                pos = [ (L "allS" [ "x" ]) ];
                neg = [ (L "a" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        (genProgram.aggregate {
          source = r;
          groups = [ "g" ];
          tuples = [
            {
              group = "g";
              member = "s0";
              rel = "a";
              args = [ "s0" ];
              value = 5;
            }
          ];
          comparison = {
            measure = "min";
            op = ">";
            bound = 0;
          };
        }).groups.g.decision;
      expected = "undefined";
    };

    # A1: string `atom` in `interpretation` or string `head` in `extraDeclarations` for declared relation is refused
    test-refuse-string-atom-interpretation-for-declared-rel = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            interpretation = [
              {
                atom = pq.atom "p" [ "s0" ];
                verdict = "undefined";
              }
            ];
            rules = [ ];
          }
        )
      );
      expected = true;
    };

    test-refuse-string-head-extra-decl-for-declared-rel = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            extraDeclarations = [
              {
                head = pq.atom "p" [ "s0" ];
                relata = [ "s0" ];
              }
            ];
            rules = [ ];
          }
        )
      );
      expected = true;
    };

    # A2 + A3: `facts` with `undefined` tuples, carried across `prior` into pass 3, protected from rule heads
    test-facts-undefined-carried-across-prior = {
      expr =
        let
          s2 = genProgram.relationalProgram {
            domains = base.domains // {
              g = [ "g" ];
            };
            facts = {
              over = {
                signature = [ "g" ];
                tuples = [ ];
                undefined = [ [ "g" ] ];
              };
            };
            prior = pq;
            relations = {
              reject = [ "g" ];
            };
            rules = [
              {
                name = "rej";
                head = L "reject" [ "x" ];
                pos = [ (L "over" [ "x" ]) ];
              }
            ];
            complete = true;
          };
          s3 = genProgram.relationalProgram {
            domains = base.domains // {
              g = [ "g" ];
            };
            facts = { };
            prior = s2;
            relations = {
              later = [ "g" ];
            };
            rules = [
              {
                name = "lat";
                head = L "later" [ "x" ];
                pos = [ (L "reject" [ "x" ]) ];
              }
            ];
            complete = true;
          };
        in
        {
          s2_over = tv s2.model (s2.atom "over" [ "g" ]);
          s2_rej = tv s2.model (s2.atom "reject" [ "g" ]);
          s3_over = tv s3.model (s3.atom "over" [ "g" ]);
          s3_lat = tv s3.model (s3.atom "later" [ "g" ]);
        };
      expected = {
        s2_over = "U";
        s2_rej = "U";
        s3_over = "U";
        s3_lat = "U";
      };
    };

    test-refuse-rule-head-on-undefined-fact-relation = {
      expr = refused (
        genProgram.relationalProgram {
          domains = {
            g = [ "g" ];
          };
          facts = {
            over = {
              signature = [ "g" ];
              tuples = [ ];
              undefined = [ [ "g" ] ];
            };
          };
          relations = {
            r = [ "g" ];
          };
          rules = [
            {
              name = "bad";
              head = L "over" [ "x" ];
              pos = [ (L "over" [ "x" ]) ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # A4: `extraDeclarations` `{ rel; args; }` rejects out-of-domain arg and wrong arity
    test-refuse-extra-decl-out-of-domain-arg = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            extraDeclarations = [
              {
                rel = "p";
                args = [ "nobody" ];
              }
            ];
            rules = [ ];
          }
        )
      );
      expected = true;
    };

    test-refuse-extra-decl-empty-args = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            extraDeclarations = [
              {
                rel = "p";
                args = [ ];
              }
            ];
            rules = [ ];
          }
        )
      );
      expected = true;
    };

    # Unresolved relatum in extraDeclarations is refused by `program`'s frozen set
    test-refuse-unresolved-relatum-in-extra-declaration = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            rules = [ ];
            extraDeclarations = [
              {
                head = "h";
                relata = [ "nobody" ];
              }
            ];
          }
        )
      );
      expected = true;
    };

    # Unread group `h` with throwing value/atom does not break reading group `g`
    test-aggregate-unread-group-stays-lazy = {
      expr =
        let
          agg = genProgram.aggregate {
            source = pq;
            groups = [
              "g"
              "h"
            ];
            tuples = [
              {
                group = "g";
                member = "s0";
                rel = "q";
                args = [ "s0" ];
                value = 4;
              }
              {
                group = "h";
                member = "s0";
                atom = throw "unread group h MUST NOT be forced";
                value = "not-an-int";
              }
            ];
          };
        in
        agg.groups.g.sum;
      expected = 4;
    };

    # .facts on true, undefined, and withheld (refused on withheld)
    test-aggregate-facts-true-and-undefined = {
      expr =
        let
          r = genProgram.relationalProgram {
            domains = {
              s = [
                "s0"
                "s1"
              ];
            };
            facts = {
              allS = {
                signature = [ "s" ];
                tuples = [
                  [ "s0" ]
                  [ "s1" ]
                ];
              };
              seed = {
                signature = [ "s" ];
                tuples = [ [ "s0" ] ];
              };
            };
            relations = {
              a = [ "s" ];
              b = [ "s" ];
            };
            rules = [
              {
                name = "a";
                head = L "a" [ "x" ];
                pos = [ (L "seed" [ "x" ]) ];
              }
              {
                name = "a2";
                head = L "a" [ "x" ];
                pos = [ (L "allS" [ "x" ]) ];
                neg = [ (L "b" [ "x" ]) ];
              }
              {
                name = "b";
                head = L "b" [ "x" ];
                pos = [ (L "allS" [ "x" ]) ];
                neg = [ (L "a" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
          agg = genProgram.aggregate {
            source = r;
            groups = [
              "g_true"
              "g_undef"
            ];
            tuples = [
              {
                group = "g_true";
                member = "s0";
                rel = "a";
                args = [ "s0" ];
                value = 2;
              }
              {
                group = "g_undef";
                member = "s1";
                rel = "a";
                args = [ "s1" ];
                value = 2;
              }
            ];
            comparison = {
              measure = "sum";
              op = ">=";
              bound = 1;
            };
          };
        in
        agg.facts "g";
      expected = {
        signature = [ "g" ];
        tuples = [ [ "g_true" ] ];
        undefined = [ [ "g_undef" ] ];
      };
    };

    test-aggregate-facts-refuses-withheld = {
      expr = refused (
        let
          r = genProgram.relationalProgram {
            domains = {
              s = [ "s0" ];
            };
            facts = {
              allS = {
                signature = [ "s" ];
                tuples = [ [ "s0" ] ];
              };
            };
            relations = {
              a = [ "s" ];
            };
            rules = [
              {
                name = "a";
                head = L "a" [ "x" ];
                pos = [ (L "allS" [ "x" ]) ];
              }
            ];
            complete = false;
            prior = null;
          };
          agg = genProgram.aggregate {
            source = r;
            groups = [ "g" ];
            tuples = [
              {
                group = "g";
                member = "s0";
                rel = "a";
                args = [ "s0" ];
                value = 1;
              }
            ];
            comparison = {
              measure = "count";
              op = ">=";
              bound = 1;
            };
          };
        in
        agg.facts "g"
      );
      expected = true;
    };

    # Group named `facts` stays disjoint from `agg.facts`
    test-aggregate-group-named-facts-disjoint = {
      expr =
        let
          agg = genProgram.aggregate {
            source = pq;
            groups = [ "facts" ];
            tuples = [
              {
                group = "facts";
                member = "s0";
                rel = "q";
                args = [ "s0" ];
                value = 3;
              }
            ];
            comparison = {
              measure = "sum";
              op = ">";
              bound = 1;
            };
          };
        in
        {
          groupSum = agg.groups.facts.sum;
          table = agg.facts "g";
        };
      expected = {
        groupSum = 3;
        table = {
          signature = [ "g" ];
          tuples = [ [ "facts" ] ];
          undefined = [ ];
        };
      };
    };

    # Plain extraDeclarations cannot read a declared relation by raw string in `pos`
    test-refuse-plain-extra-decl-reading-declared-rel-string = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              p = [ "s" ];
            };
            extraDeclarations = [
              {
                head = "reserve";
                pos = [ (pq.atom "p" [ "s0" ]) ];
                relata = [ ];
              }
            ];
            rules = [ ];
          }
        )
      );
      expected = true;
    };

    # One atom under two member names in the same group is refused
    test-refuse-same-atom-two-members = {
      expr = refused (
        genProgram.aggregate {
          source = pq;
          groups = [ "g" ];
          tuples = [
            {
              group = "g";
              member = "m1";
              rel = "q";
              args = [ "s0" ];
              value = 1;
            }
            {
              group = "g";
              member = "m2";
              rel = "q";
              args = [ "s0" ];
              value = 1;
            }
          ];
        }
      );
      expected = true;
    };

    # B2: plain extraDeclarations reading declared relation via `when` string is refused,
    # while typed head with `when` (no `pos`/`neg` injected) and plain head with `{ rel; args; }` work
    test-refuse-plain-extra-decl-when-declared-rel-string = {
      expr = refused (
        genProgram.relationalProgram (
          base
          // {
            relations = {
              blocked = [ "s" ];
            };
            extraDeclarations = [
              {
                head = "alarm";
                when = T.term.not (T.term.has (pq.atom "blocked" [ "so" ]));
                relata = [ ];
              }
            ];
            rules = [ ];
          }
        )
      );
      expected = true;
    };

    test-typed-extra-decl-with-when = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              extraDeclarations = [
                {
                  rel = "p";
                  args = [ "s0" ];
                  when = T.term.always;
                }
              ];
              rules = [ ];
            }
          );
        in
        tv r.model (r.atom "p" [ "s0" ]);
      expected = "T";
    };

    test-plain-extra-decl-with-record-neg = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              extraDeclarations = [
                {
                  head = "alarm";
                  neg = [
                    {
                      rel = "p";
                      args = [ "s0" ];
                    }
                  ];
                  relata = [ ];
                }
              ];
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          );
        in
        tv r.model "alarm";
      expected = "F";
    };

    test-atom-refuses-misspelt-relation = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          );
        in
        refused (r.atom "violatoin" [ "s0" ]);
      expected = true;
    };

    test-atom-refuses-wrong-arity = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          );
        in
        refused (
          r.atom "p" [
            "s0"
            "s1"
          ]
        );
      expected = true;
    };

    test-door-refuses-unknown-arg = {
      expr =
        refused (
          genProgram.relationalProgram (
            base
            // {
              interpretaton = [ ];
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          )
        )
        && refused (
          let
            r = genProgram.relationalProgram (
              base
              // {
                relations = {
                  p = [ "s" ];
                };
                rules = [
                  {
                    name = "p0";
                    head = L "p" [ "x" ];
                    pos = [ (L "onlyS0" [ "x" ]) ];
                  }
                ];
              }
            );
          in
          genProgram.aggregate {
            source = r;
            groups = [ "g" ];
            tuples = [ ];
            comparision = {
              measure = "count";
              op = ">=";
              bound = 0;
            };
          }
        );
      expected = true;
    };

    test-empty-min-max-false-every-comparison = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          );
          ops = [
            "<"
            "<="
            ">"
            ">="
            "=="
            "!="
          ];
          evalOp =
            measure: op:
            (genProgram.aggregate {
              source = r;
              groups = [ "g" ];
              tuples = [ ];
              comparison = {
                inherit measure op;
                bound = 0;
              };
            }).groups.g.decision;
        in
        {
          min = map (evalOp "min") ops;
          max = map (evalOp "max") ops;
        };
      expected = {
        min = [
          "false"
          "false"
          "false"
          "false"
          "false"
          "false"
        ];
        max = [
          "false"
          "false"
          "false"
          "false"
          "false"
          "false"
        ];
      };
    };

    test-atom-refuses-unregistered-entity-and-keeps-ungrounded-false = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          );
        in
        {
          unregistered = refused (r.atom "p" [ "ghost" ]);
          ungrounded = tv r.model (r.atom "p" [ "s1" ]);
        };
      expected = {
        unregistered = true;
        ungrounded = "F";
      };
    };

    test-unmade-rule-instance-not-declined = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              facts = base.facts // {
                allS = {
                  signature = [ "s" ];
                  tuples = [
                    [ "s0" ]
                    [ "s1" ]
                  ];
                };
              };
              relations = {
                p = [ "s" ];
                e = [
                  "s"
                  "s"
                ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
                {
                  name = "e";
                  head =
                    (L "e" [
                      "x"
                      "y"
                    ])
                    // {
                      label = "e";
                    };
                  pos = [
                    (L "p" [ "x" ])
                    (L "allS" [ "y" ])
                  ];
                }
              ];
            }
          );
          edges = genProgram.ruleEdges r.model r.declarations;
        in
        {
          reached = map (x: "${x.from}>${x.to}") edges.reached;
          declined = map (x: "${x.from}>${x.to}") edges.declined;
        };
      expected = {
        reached = [
          "s0>s0"
          "s0>s1"
        ];
        declined = [ ];
      };
    };

    test-public-domains-signatures-interpretation = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          );
        in
        {
          inherit (r) domains signatures interpretation;
        };
      expected = {
        domains = {
          s = [
            "s0"
            "s1"
          ];
        };
        signatures = {
          onlyS0 = [ "s" ];
          p = [ "s" ];
        };
        interpretation = [ ];
      };
    };

    test-prior-delta-domain-keeps-first-pass-ids = {
      expr =
        let
          p1 = genProgram.relationalProgram {
            domains = {
              s = [ "s0" ];
            };
            facts = {
              onlyS0 = {
                signature = [ "s" ];
                tuples = [ [ "s0" ] ];
              };
            };
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "p0";
                head = L "p" [ "x" ];
                pos = [ (L "onlyS0" [ "x" ]) ];
              }
            ];
            complete = false;
            prior = null;
          };
          p2 = genProgram.relationalProgram {
            domains = {
              s = [ "s1" ];
            };
            relations = {
              q = [ "s" ];
            };
            rules = [
              {
                name = "q0";
                head = L "q" [ "x" ];
                pos = [
                  {
                    rel = "p";
                    args = [ { id = "s0"; } ];
                  }
                  (L "p" [ "x" ])
                ];
              }
            ];
            complete = true;
            prior = p1;
          };
        in
        {
          served = tv p2.model (p2.atom "q" [ "s0" ]);
          misspelt = refused (p2.atom "q" [ "s99" ]);
        };
      expected = {
        served = "T";
        misspelt = true;
      };
    };

    test-public-reading-two-passes-and-lazy-over-throwing-body = {
      expr =
        let
          p1 = genProgram.relationalProgram {
            domains = {
              s = [ "s0" ];
            };
            facts = {
              f1 = {
                signature = [ "s" ];
                tuples = [ [ "s0" ] ];
              };
            };
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "r1";
                head = L "p" [ "x" ];
                pos = [ (L "f1" [ "x" ]) ];
              }
            ];
            interpretation = [
              {
                rel = "p";
                args = [ "s0" ];
                verdict = "true";
              }
            ];
            complete = false;
            prior = null;
          };
          p2 = genProgram.relationalProgram {
            domains = {
              s = [ "s1" ];
            };
            facts = {
              f2 = {
                signature = [ "s" ];
                tuples = [ [ "s1" ] ];
              };
            };
            relations = {
              q = [ "s" ];
            };
            rules = [
              {
                name = "r2";
                head = L "q" [ "x" ];
                pos = [ (L "f2" [ "x" ]) ];
              }
            ];
            interpretation = [
              {
                rel = "q";
                args = [ "s1" ];
                verdict = "undefined";
              }
            ];
            extraDeclarations = [
              {
                head = throw "UNREAD-OPAQUE-BODY";
                relata = [ ];
              }
            ];
            complete = true;
            prior = p1;
          };
        in
        {
          inherit (p2) domains signatures;
          interpCount = builtins.length p2.interpretation;
          interpAtoms = map (x: x.atom) p2.interpretation;
        };
      expected = {
        domains = {
          s = [
            "s0"
            "s1"
          ];
        };
        signatures = {
          f1 = [ "s" ];
          f2 = [ "s" ];
          p = [ "s" ];
          q = [ "s" ];
        };
        interpCount = 2;
        interpAtoms = [
          (rawAtom "p" [ "s0" ])
          (rawAtom "q" [ "s1" ])
        ];
      };
    };

    test-atom-non-list-args-refused-by-name = {
      expr =
        let
          r = genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [ (L "onlyS0" [ "x" ]) ];
                }
              ];
            }
          );
        in
        refused (r.atom "p" "s0");
      expected = true;
    };

    test-rule-literal-non-list-args-refused-by-name = {
      expr =
        refused
          (genProgram.relationalProgram (
            base
            // {
              relations = {
                p = [ "s" ];
              };
              rules = [
                {
                  name = "p0";
                  head = L "p" [ "x" ];
                  pos = [
                    {
                      rel = "onlyS0";
                      args = "x";
                    }
                  ];
                }
              ];
            }
          )).declarations;
      expected = true;
    };
  };
}
