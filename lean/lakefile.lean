import Lake
open Lake DSL

package «exact_martingale» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «ExactMartingale» where
  roots := #[`ExactMartingale]
