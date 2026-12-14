import Lake
open Lake DSL

package baricz_ponnusamy where
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib BariczPonnusamy where
  roots := #[`BariczPonnusamy]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
