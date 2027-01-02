# WHICH ABSENCES A FIRING STATES, under `supplies` and `suppliedFact`. A firing states `not <given:name@at>` for
# a name it read and did not find. It does not for a name its own body gives there: no atom says that nobody
# else gives it, so that one is carried as unnamed. A row is one declaration of a firing at `p`:
# "body said | the absences stated | the unnamed coordinate".
{
  genProgram,
  prelude,
  scope,
  algebra,
  identity,
  T,
  ...
}:
let
  v = import ./_fixtures/views.nix {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };
  inherit (v) give say;
  names = v.names // {
    inherit (v) suppliedFact;
  };
  rows =
    bodies:
    let
      r = v.settle 24 names null (v.apps { } bodies);
      stated =
        d: builtins.filter builtins.isList (builtins.split ''"given:([^"]*)"'' (builtins.toJSON d.when));
      row =
        d: f:
        "${f.policy} ${f.payload.said or "gives"} | ${toString (map builtins.head (stated d))} | ${
          d.__unnamedAbsence.coordinate or "-"
        }";
      of = builtins.listToAttrs (
        map (f: {
          name = f.head;
          value = f;
        }) (builtins.attrValues r.firings)
      );
    in
    prelude.unique (
      builtins.sort builtins.lessThan (
        builtins.concatMap (d: if of ? ${d.head} then [ (row d of.${d.head}) ] else [ ]) r.declarations
      )
    );
  # A body that reads `x`, and `z`, and gives `x`.
  own =
    {
      desk,
      x ? null,
      z ? null,
      ...
    }:
    [ (give { x = "own"; }) ];
  reader =
    {
      desk,
      x ? null,
      ...
    }:
    [ (say (if x == null then "nobody" else x)) ];
  cell = expected: expr: { inherit expr expected; };
in
{
  flake.tests.views-own-names = {
    test-a-name-given-twice =
      cell
        [
          "a gives | z@p | -"
          "a gives | z@p | x"
          "b gives |  | -"
          "b gives |  | x"
          "r nobody | x@p | -"
          "r other |  | -"
          "r own |  | -"
        ]
        (rows {
          a = own;
          b =
            {
              desk,
              x ? null,
              ...
            }:
            [ (give { x = "other"; }) ];
          r = reader;
        });
    test-a-name-nobody-gives =
      cell
        [
          "a gives | z@p | x"
          "r nobody | x@p | -"
          "r own |  | -"
        ]
        (rows {
          a = own;
          r = reader;
        });
    test-a-misspelt-name =
      cell
        [
          "a gives |  | -"
          "r nobody | hsot@p | -"
        ]
        (rows {
          a = { desk, ... }: [ (give { host = "h"; }) ];
          r =
            {
              desk,
              hsot ? null,
              ...
            }:
            [ (say (if hsot == null then "nobody" else hsot)) ];
        });
    test-a-body-that-throws-and-nobody-asks =
      cell
        [
          "a gives | z@p | x"
          "boom calm |  | -"
          "boom calm | x@p | -"
          "r nobody | x@p | -"
          "r own |  | -"
        ]
        (rows {
          a = own;
          boom =
            {
              desk,
              x ? null,
              ...
            }:
            [ (say (if x == "never" then throw "asked" else "calm")) ];
          r = reader;
        });
    test-an-unread-value-that-throws =
      cell
        [
          "a gives |  | -"
          "r nobody | x@p | -"
        ]
        (rows {
          a = { desk, ... }: [ (give { unread = throw "read"; }) ];
          r = reader;
        });
  };
}
