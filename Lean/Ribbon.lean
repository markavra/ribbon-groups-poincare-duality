module

public import Ribbon.Abelian
public import Ribbon.Application
public import Ribbon.Integral
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command

/-!
Audit declarations transitively, including dependencies on imported theorems.
Fail the build on unexpected axioms or an empty selection of modules.
-/
@[expose] public section

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut count : Nat := 0
  for n in env.header.moduleNames, md in env.header.moduleData do
    if !(`Ribbon).isPrefixOf n then continue
    count := count + 1
    for decl in md.constNames do
      let axioms ← collectAxioms decl
      for a in axioms do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {decl} ({n})"
      checked := checked + 1
  if count < 21 || checked == 0 then
    throwError "Incomplete project audit"
  logInfo m!"Axiom audit passed for {checked} declarations in {count} Ribbon modules."

#print axioms Ribbon.matrixConservative_of_indicable
#print axioms Ribbon.dual_vanishes_of_indicable
#print axioms Ribbon.both_duals
#print axioms Ribbon.relative_criterion
#print axioms Ribbon.relative_vanishing_iff_ext
#print axioms Ribbon.Asphericity.contract_low_degrees
#print axioms Ribbon.Asphericity.acyclic_from_degree_two
#print axioms Ribbon.injective_of_additive_split_coinvariants
#print axioms Ribbon.Asphericity.ordinary_split
#print axioms Ribbon.Asphericity.integral_acyclic



#print axioms Ribbon.TreePresentation.split
#print axioms Ribbon.tree_kernel_vanishing
#print axioms Ribbon.tree_abelianization_dual
#print axioms Ribbon.tree_cocycle_descends
#print axioms Ribbon.tree_cocycle_dual

