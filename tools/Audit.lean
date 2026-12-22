/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GeneralizedSpectralConjecture
import Lean

/-!
# Strict Three-Axiom & Owned-Declaration Audit

Audits every module in the `GeneralizedSpectralConjecture` package:
1. Verifies exact module inventory (all 18 project modules imported, none missing or extra).
2. Inspects every declaration owned by any project module:
   - forbids `axiom`, `opaque`, `unsafe`, `@[extern]`, and `@[implemented_by]`;
   - forbids hand-written `partial` definitions (only compiler-generated `._unsafe_rec` helpers
     whose parent is a `.safe` definition AND which have zero incoming references from any OTHER
     owned declaration — scanning types, values, ALL theorem proof bodies via
     `ConstantInfo.getUsedConstantsAsSet`, and recursor rules — are permitted);
   - verifies `Lean.collectAxioms` is a subset of `[propext, Classical.choice, Quot.sound]`.
3. Directly enumerates `env.constants.map₁` for all non-private constants under `GeneralizedSpectralConjecture.PaperStatements` (matched structurally via `Name.isPrefixOf` and `!isPrivateName`, covering nested sub-namespaces and underscore-prefixed public names) and requires an exact bidirectional set match with `paperDeclarations` (zero missing, extra, or duplicate entries), then verifies their axioms.
-/

open Lean

namespace GeneralizedSpectralConjecture.Audit

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def expectedModules : List Name :=
  [ `GeneralizedSpectralConjecture
  , `GeneralizedSpectralConjecture.Defs
  , `GeneralizedSpectralConjecture.SubringDichotomy
  , `GeneralizedSpectralConjecture.ShiftEquivAlgebra
  , `GeneralizedSpectralConjecture.WeightedSeries
  , `GeneralizedSpectralConjecture.StrongShiftEquiv
  , `GeneralizedSpectralConjecture.ScalarRenewal
  , `GeneralizedSpectralConjecture.HolomorphicRing
  , `GeneralizedSpectralConjecture.DenseNormalization
  , `GeneralizedSpectralConjecture.IntegerInterpolation
  , `GeneralizedSpectralConjecture.IntegerNormalization
  , `GeneralizedSpectralConjecture.GraphAssembly
  , `GeneralizedSpectralConjecture.MainTheorem
  , `GeneralizedSpectralConjecture.Necessity
  , `GeneralizedSpectralConjecture.QuadraticDirect
  , `GeneralizedSpectralConjecture.Examples
  , `GeneralizedSpectralConjecture.ConcreteCertificates
  , `GeneralizedSpectralConjecture.PaperStatements
  ]

def paperDeclarations : List Name :=
  [ `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_sufficiency
  , `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_integer_sufficiency
  , `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_necessity
  , `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_iff
  , `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_integer_iff
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_2_1_dense
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_2_1_integer
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_2_2_scalar_peeling
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_3_1_polynomial_normalization_seq
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_3_1_polynomial_normalization
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation_pointSet
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation_openUnitDisk
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_3_3_integer_two_entry
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_4_1_graph_mixing_eventually
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_4_1_graph_mixing
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_5_1_graph_assembly_abstract
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_5_1_graph_assembly
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_6_1_graph_module_privatePath
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_6_1_graph_module
  , `GeneralizedSpectralConjecture.PaperStatements.lemma_6_2_shiftEquivalent_of_dimModule
  , `GeneralizedSpectralConjecture.PaperStatements.strongShiftEquivalent_of_elemPolyEquiv
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_7_1_quadratic_direct
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_7_2_quadratic_size_bound
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_7_2_quadratic_asymptotic_bound
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_8_1_order_three_family
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_8_1_order_three_all_mod3
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_8_2_rank_two_trace_bound
  , `GeneralizedSpectralConjecture.PaperStatements.example_bh1993_optimal_order4
  , `GeneralizedSpectralConjecture.PaperStatements.proposition_8_3_minimum_order_four_family
  , `GeneralizedSpectralConjecture.PaperStatements.example_M_optimal_order3
  , `GeneralizedSpectralConjecture.PaperStatements.example_uniform_family_order31
  , `GeneralizedSpectralConjecture.PaperStatements.example_B33_order31_lag29
  , `GeneralizedSpectralConjecture.PaperStatements.example_B313_order31_lag29
  , `GeneralizedSpectralConjecture.PaperStatements.example_M_order31_from_family
  , `GeneralizedSpectralConjecture.PaperStatements.example_forward_diag8_J2_order33
  , `GeneralizedSpectralConjecture.PaperStatements.example_nonfield_Z_sqrt2_half_order20
  , `GeneralizedSpectralConjecture.PaperStatements.example_laurent_two_hub_two_stage_order23
  ]

def isProjectModule (modName : Name) : Bool :=
  modName == `GeneralizedSpectralConjecture ||
    modName.toString.startsWith "GeneralizedSpectralConjecture."

def isCompilerUnsafeRec (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent "_unsafe_rec" =>
    match env.find? parent with
    | some (.defnInfo pval) => pval.safety == .safe
    | _ => false
  | _ => false

def isPaperStatementsExport (n : Name) : Bool :=
  (`GeneralizedSpectralConjecture.PaperStatements).isPrefixOf n &&
    n != `GeneralizedSpectralConjecture.PaperStatements && !isPrivateName n

def requireAllExports (expected : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut seen : List Name := []
  for (n, _) in env.constants.map₁.toList do
    if isPaperStatementsExport n then
      seen := n :: seen
  let missing := expected.filter fun n => !seen.contains n
  let extra := seen.filter fun n => !expected.contains n
  let dupCount := expected.length - expected.eraseDups.length
  IO.println s!"ACTUAL {seen.length} EXPECTED {expected.length} MISSING {missing} EXTRA {extra}"
  unless missing.isEmpty && extra.isEmpty && dupCount == 0 do
    throwError "public declaration set mismatch: actual={seen.length}, expected={expected.length}, missing={missing}, extra={extra}, duplicates={dupCount}"

def runAudit : MetaM Unit := do
  let env ← getEnv
  -- 1. Verify exact module inventory
  let modNames := env.header.moduleNames
  let mut foundMods : List Name := []
  let mut ownedModIdxs : List Nat := []
  for idx in [:modNames.size] do
    let m := modNames[idx]!
    if isProjectModule m then
      foundMods := m :: foundMods
      ownedModIdxs := idx :: ownedModIdxs
  for m in expectedModules do
    if !(foundMods.contains m) then
      throwError "Missing expected project module: {m}"
  for m in foundMods do
    if !(expectedModules.contains m) then
      throwError "Unexpected uninventoried project module: {m}"

  -- 2. Audit every constant owned by any project module
  let mut ownedDecls : List (Name × ConstantInfo) := []
  let mut theoremBodies : Nat := 0
  let mut compilerPartialAux : List Name := []
  let mut badDecls : List String := []
  for (name, info) in env.constants.map₁.toList do
    match env.getModuleIdxFor? name with
    | some modIdx =>
      if ownedModIdxs.contains modIdx.toNat then
        ownedDecls := (name, info) :: ownedDecls
        if info.isUnsafe then
          badDecls := s!"UNSAFE: {name}" :: badDecls
        if Lean.isExtern env name then
          badDecls := s!"EXTERN: {name}" :: badDecls
        if (Lean.Compiler.getImplementedBy? env name).isSome then
          badDecls := s!"IMPLEMENTED_BY: {name}" :: badDecls
        match info with
        | .axiomInfo _ => badDecls := s!"AXIOM: {name}" :: badDecls
        | .opaqueInfo _ => badDecls := s!"OPAQUE: {name}" :: badDecls
        | .thmInfo _ => theoremBodies := theoremBodies + 1
        | .defnInfo val =>
          if val.safety == .partial then
            if isCompilerUnsafeRec env name then
              compilerPartialAux := name :: compilerPartialAux
            else
              badDecls := s!"PARTIAL_DEFN: {name}" :: badDecls
        | _ => pure ()
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          if !(allowedAxioms.contains ax) then
            badDecls := s!"FORBIDDEN_AXIOM {ax} in {name}" :: badDecls
    | none => pure ()

  -- Scan ALL owned declarations (including theorem proof bodies via getUsedConstantsAsSet and recursor rules)
  -- to distinguish self-edges from incoming edges to compiler-generated `._unsafe_rec` helpers.
  let mut selfEdges : Nat := 0
  let mut nonselfRefs : Nat := 0
  if !compilerPartialAux.isEmpty then
    for (name, info) in ownedDecls do
      let mut usedSet := info.getUsedConstantsAsSet
      if let .recInfo rval := info then
        for rule in rval.rules do
          usedSet := rule.rhs.getUsedConstants.foldl (fun s c => s.insert c) usedSet
      for u in compilerPartialAux do
        if usedSet.contains u then
          if name == u then
            selfEdges := selfEdges + 1
          else
            nonselfRefs := nonselfRefs + 1
            badDecls := s!"REF_TO_COMPILER_PARTIAL {u} from {name}" :: badDecls

  if !badDecls.isEmpty then
    throwError "Audit failures:
{String.intercalate "
" badDecls.reverse}"

  requireAllExports paperDeclarations

  -- 3. Verify all 38 canonical paper declarations and print their exact axiom sets
  for decl in paperDeclarations do
    let some _ := env.find? decl
      | throwError "Missing PaperStatements declaration: {decl}"
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if !(allowedAxioms.contains ax) then
        throwError "PaperStatements declaration {decl} uses forbidden axiom {ax}"
    let axStr := String.intercalate ", " (axioms.toList.map toString)
    IO.println s!"PAPER_DECL_OK {decl} : [{axStr}]"

  IO.println s!"AUDITED_MODULES {expectedModules.length}"
  IO.println s!"AUDITED_OWNED_DECLARATIONS {ownedDecls.length}"
  IO.println s!"AUDITED_THEOREM_BODIES {theoremBodies}"
  IO.println s!"AUDITED_COMPILER_PARTIAL_AUX {compilerPartialAux.length} (self_edges={selfEdges}, nonself_refs={nonselfRefs})"
  IO.println s!"AUDITED_PAPER_DECLARATIONS {paperDeclarations.length}"
  IO.println "OWNED_AXIOM_AUDIT_PASSED"

#eval runAudit

end GeneralizedSpectralConjecture.Audit
