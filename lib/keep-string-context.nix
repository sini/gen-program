field: winner: others:
builtins.foldl' (
  kept: d:
  let
    value = field d;
  in
  if builtins.hasContext value then kept + builtins.substring 0 0 value else kept
) winner others
