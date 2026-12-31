# BODIES THAT ARE CLOSURES, behind a door of this suite's own: gen-rules, whose door a consumer passes,
# takes this library, so it cannot be an input here. The door keeps gen-rules' contract in what the bridge
# reads: a closure is registered under `refId`'s identifier with the names of its header (`null` where it
# has none), is handed those names of the context (the whole context where it has none), and a closure in
# the list it returns is a nested door clause under the sources the outer one took.
{
  genProgram,
  prelude,
  T,
}:
let
  late = import ./late-coordinates.nix { inherit genProgram T; };
  inherit (T) refId;
  t = T.term;
  inherit (builtins)
    attrNames
    functionArgs
    hashString
    intersectAttrs
    isFunction
    ;

  headerOf = f: if functionArgs f == { } then null else attrNames (functionArgs f);
  required =
    f: t.all (map t.has (builtins.filter (n: !(functionArgs f).${n}) (attrNames (functionArgs f))));
  clause = when: id: {
    inherit when;
    body = t.ref id;
    emits = [
      "k"
      "delivery"
    ];
    binds = null;
    suppresses = null;
  };
  idOf =
    site: f:
    (refId {
      declared = {
        inherit site;
        reads = headerOf f;
      };
    }).right;

  # `closures`: site -> closure.
  doorOf =
    closures:
    let
      registered = builtins.listToAttrs (
        map (site: {
          name = idOf site closures.${site};
          value = closures.${site};
        }) (attrNames closures)
      );
    in
    {
      id,
      context,
      sources,
      captured,
    }:
    let
      f = if captured == null then registered.${id} else captured;
      takes = if headerOf f == null then context else functionArgs f;
      nested =
        i: g:
        (refId {
          nested = {
            outer = id;
            sources = intersectAttrs (intersectAttrs takes context) sources;
            position = [ i ];
            reads = headerOf g;
          };
        }).right;
      returned = f (intersectAttrs takes context);
    in
    {
      right = {
        output = prelude.imap0 (
          i: x: if isFunction x then clause (required x) (nested i x) else x
        ) returned;
        scope = builtins.listToAttrs (
          builtins.filter (x: isFunction x.value) (
            prelude.imap0 (i: x: {
              name = if isFunction x then nested i x else toString i;
              value = x;
            }) returned
          )
        );
      };
    };

  sourceOf = n: "s:${hashString "sha256" n}";
  # One application of the closure registered at `name`, every name of `context` with a source.
  app = context: name: f: {
    body = genProgram.body {
      inherit name;
      declared = [
        "desk"
        "x"
        "y"
      ];
      clauses = [ (clause (required f) (idOf name f)) ];
    };
    inherit context;
    at = "p";
    when = t.always;
    sources = builtins.mapAttrs (n: _: sourceOf n) context;
    door = doorOf { ${name} = f; };
  };
  appsOf = context: closures: map (n: app context n closures.${n}) (attrNames closures);
  fire = names: apps: genProgram.instanceDeclarations names apps;
  idsOf = apps: attrNames (fire late.named apps).firings;

  say = f: {
    ctor = "deliver";
    payload = { inherit f; };
  };
  give = payload: {
    ctor = "member";
    kind = "k";
    inherit payload;
  };
  desk.desk = 1;
  grown = desk // {
    x = "v";
  };
  # Pass by pass over the two contexts, beside one pass over the last.
  staged =
    names: closures:
    let
      first = (fire names (appsOf desk closures)).declarations;
      last = (fire names (appsOf grown closures)).declarations;
    in
    late.solve (late.solve null false first) true (first ++ last);
  single =
    names: context: closures:
    late.solve null true (fire names (appsOf context closures)).declarations;
in
{
  inherit
    app
    appsOf
    clause
    desk
    fire
    give
    grown
    idOf
    idsOf
    late
    say
    single
    staged
    t
    ;
}
