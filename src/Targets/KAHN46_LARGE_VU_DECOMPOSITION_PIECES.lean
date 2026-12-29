import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuPieces

theorem verify_kahn46_large_vu_decomposition_pieces :
    ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.DensePiecesTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuPieces.extracting_dense_pieces
