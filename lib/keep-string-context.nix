field: winner: others:
let
  contextual = builtins.filter builtins.hasContext (map field others);
in
if contextual == [ ] then
  winner
else
  winner + builtins.concatStringsSep "" (map (builtins.substring 0 0) contextual)
