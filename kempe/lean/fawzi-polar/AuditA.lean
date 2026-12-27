import Fawzi.ADimension
import Fawzi.ALeading
import Fawzi.Minimum
import Fawzi.RouteA

/-! Public audit. Regenerate with python -B verify.py --a --prepare. -/

#print Fawzi.affineMatrix
#print Fawzi.spectrahedron
#print Fawzi.polar
#print Fawzi.BoundaryEquation
#print Fawzi.boundaryDegrees
#print Fawzi.HasEquation
#print Fawzi.DegreeBound
#print Fawzi.Body
#print Fawzi.Realization
#print Fawzi.Verified
#print Fawzi.A.target
#print Fawzi.B.target
#print Fawzi.A.gridU
#print Fawzi.A.gridLMI
#print Fawzi.A.pencilOrigH
#print Fawzi.A.pencilIntH
#print Fawzi.A.setOrig
#print Fawzi.A.setInt
#print Fawzi.A.uniformTarget
#check Fawzi.A.bodyOrig
#check Fawzi.A.bodyInt
#check Fawzi.A.contactChart_int
#check Fawzi.A.dot_eOrig
#check Fawzi.A.dot_fOrig
#check Fawzi.A.mem_orig_lmi
#check Fawzi.A.orig_top
#check Fawzi.A.orig_top_unique
#check Fawzi.A.origY_continuous
#check Fawzi.A.orig_lambda_continuous
#check Fawzi.A.orig_chart_limit
#check Fawzi.A.orig_gridCost_limit
#check Fawzi.A.orig_lift
#check Fawzi.A.orig_normalize
#check Fawzi.A.orig_lift_cost
#check Fawzi.A.contactChart_orig
#check Fawzi.A.circle_eval_arc
#check Fawzi.A.circle_eval_gap
#check Fawzi.A.circle_eval_reference
#check Fawzi.A.circleDen_eventually_pos
#check Fawzi.A.circle_not_isUnit
#check Fawzi.A.remove_circle_factors
#check Fawzi.A.eval_circleLift
#check Fawzi.A.circle_remainder
#check Fawzi.A.circle_dvd_of_reference_zero
#check Fawzi.A.circle_reference_nonzero
#check Fawzi.A.circle_expansion
#check Fawzi.A.circle_cleared_reference
#check Fawzi.A.circle_residual_degree
#check Fawzi.A.degree_via_circle
#check Fawzi.A.section_degree
#check Fawzi.A.section_eval
#check Fawzi.A.ambient_circle_order
#check Fawzi.A.bottom_zero
#check Fawzi.A.no_ray_single_block
#check Fawzi.A.no_ray_cost_blocks
#check Fawzi.A.gridX_zero_forces_x
#check Fawzi.A.gridH_injective
#check Fawzi.A.gridH_zero_forces_coordinates
#check Fawzi.A.pencilOrigH_no_ray
#check Fawzi.A.pencilIntH_no_ray
#check Fawzi.A.degree_of_contact
#check Fawzi.A.diagBlocks_psd_iff
#check Fawzi.A.diagBlocks_pd_iff
#check Fawzi.A.oneBlock_scalar
#check Fawzi.A.oneBlock_psd_iff
#check Fawzi.A.oneBlock_pd_iff
#check Fawzi.A.cost_pair_psd_iff
#check Fawzi.A.gridLMI_one_iff
#check Fawzi.A.card_HCoord
#check Fawzi.A.card_origCoord
#check Fawzi.A.card_intCoord
#check Fawzi.A.exists_expansion
#check Fawzi.A.gridEntry_next
#check Fawzi.A.gridEntry_last
#check Fawzi.A.gridLast_eq
#check Fawzi.A.gridLabel_inj_right
#check Fawzi.A.gridLabel_inj_left
#check Fawzi.A.gridB_apply
#check Fawzi.A.gridC_apply
#check Fawzi.A.gridAt_square_sum
#check Fawzi.A.gridU_square_sum
#check Fawzi.A.gridEntry_add
#check Fawzi.A.gridEntry_smul
#check Fawzi.A.gridU_add
#check Fawzi.A.gridU_smul
#check Fawzi.A.gridIndex_lt
#check Fawzi.A.gridIndex_mono_left
#check Fawzi.A.gridIndex_mono_right
#check Fawzi.A.gridAt_abs_le
#check Fawzi.A.gridLabel_later
#check Fawzi.A.gridBC_apply
#check Fawzi.A.gridBC_error
#check Fawzi.A.gridCorrection_zero
#check Fawzi.A.grid_cross_terms
#check Fawzi.A.grid_error
#check Fawzi.A.pencilInt_integral
#check Fawzi.A.directionsInt_integral
#check Fawzi.A.squareTail_of_grid_cells
#check Fawzi.A.gridChain_tendsto
#check Fawzi.A.gridTolerance_nonneg
#check Fawzi.A.gridTolerance_tendsto
#check Fawzi.A.grid_zero_data
#check Fawzi.A.grid_zero_cost
#check Fawzi.A.support_displacement_limit
#check Fawzi.A.cost_along_parameter
#check Fawzi.A.expansion_of_normalized_limit
#check Fawzi.A.support_squeeze_limit
#check Fawzi.A.contactChart_leading
#check Fawzi.A.original_support_expansion
#check Fawzi.A.integer_support_expansion
#check Fawzi.A.cone_cost_comparison
#check Fawzi.A.residual_minimum
#check Fawzi.A.grid_minimum
#check Fawzi.A.displacement_div_pow_tendsto_zero
#check Fawzi.A.poly_div_pow_limit
#check Fawzi.A.order_le_of_relation
#check Fawzi.affineMatrix_pad
#check Fawzi.spectrahedron_pad
#check Fawzi.Verified.pad
#check Fawzi.Verified.weaken
#check Fawzi.A.origScale_bounds
#check Fawzi.A.intScale_bounds
#check Fawzi.A.uniform_of_target
#check Fawzi.A.pad_original
#check Fawzi.A.pad_integer
#check Fawzi.A.pad_pencilInt_integral
#check Fawzi.A.pad_directionsInt_integral
#check Fawzi.A.card_gridIdx
#check Fawzi.A.card_origIdx
#check Fawzi.A.card_intIdx
#check Fawzi.A.gridH_isSymm
#check Fawzi.A.gridX_isSymm
#check Fawzi.A.pencilOrigH_isSymm
#check Fawzi.A.pencilIntH_isSymm
#check Fawzi.A.gridH_zero
#check Fawzi.A.gridH_add
#check Fawzi.A.gridH_smul
#check Fawzi.A.gridX_add
#check Fawzi.A.gridX_smul
#check Fawzi.A.gridX_zero
#check Fawzi.A.gridH_exists
#check Fawzi.A.gridLMI_add
#check Fawzi.A.gridLMI_smul
#check Fawzi.A.pencilOrigH_add
#check Fawzi.A.pencilOrigH_smul
#check Fawzi.A.pencilIntH_add
#check Fawzi.A.pencilIntH_smul
#check Fawzi.A.pencilOrigH_zero
#check Fawzi.A.pencilIntH_zero
#check Fawzi.A.pencilOrig_eq
#check Fawzi.A.pencilInt_eq
#check Fawzi.A.setOrig_eq
#check Fawzi.A.setInt_eq
#check Fawzi.A.realizationOrig
#check Fawzi.A.realizationInt
#check Fawzi.A.posDef_exchange
#check Fawzi.A.pencilInt_posDef
#check Fawzi.A.gridShift_pos
#check Fawzi.A.gridShift_cost
#check Fawzi.A.pencilOrig_posDef
#check Fawzi.A.mainBlock_iff_schur
#check Fawzi.A.schur_of_mainBlock
#check Fawzi.A.mainBlock_of_zero_schur
#check Fawzi.A.unit_of_zero_schur
#check Fawzi.A.intertwine_of_zero_schur
#check Fawzi.A.factor_of_zero_schur
#check Fawzi.A.commute_of_zero_schur
#check Fawzi.A.square_of_zero_schur
#check Fawzi.A.trace_diagBlocks
#check Fawzi.A.trace_gram
#check Fawzi.A.equal_trace_of_factor
#check Fawzi.A.cross_equation_of_square
#check Fawzi.A.equal_trace_of_zero_schur
#check Fawzi.A.block_squares_of_zero_schur
#check Fawzi.A.half_trace_of_zero_schur
#check Fawzi.A.cost_of_zero_schur
#check Fawzi.A.intertwine_of_small_quadratic
#check Fawzi.A.symmetric_of_small_zero_schur
#check Fawzi.A.block_diagonal_of_small_zero_schur
#check Fawzi.A.eventually_one_add_posDef
#check Fawzi.A.eventually_zero_schur_structure
#check Fawzi.A.norm_le_trace_psd
#check Fawzi.A.schur_strictFDerivAt
#check Fawzi.A.trace_square_strictFDerivAt
#check Fawzi.A.schur_minimum
#check Fawzi.A.displacement_bound
#check Fawzi.A.supportGap_bound
#check Fawzi.A.maximizing_tendsto
#check Fawzi.A.projected_gap
#check Fawzi.A.chart_gap
#check Fawzi.A.contactChart_max
#check Fawzi.A.direction_dot
#check Fawzi.A.contactChart_support
#check Fawzi.A.contactChart_arc
#check Fawzi.A.abs_le_tailMaximum
#check Fawzi.A.square_step
#check Fawzi.A.SquareTail.dominates
#check Fawzi.A.SquareTail.tailMaximum_eq
#check Fawzi.A.SquareTail.step
#check Fawzi.A.SquareTail.bound
#check Fawzi.A.SquareTail.nonzero
#check Fawzi.A.SquareTail.terminal
#check Fawzi.A.SquareTail.ideal_bound
#check Fawzi.A.SquareTail.leading_error
#check Fawzi.A.SquareTail.cost
#check Fawzi.A.SquareTail.cost_error
#check Fawzi.A.SquareTail.local_sizes
#check Fawzi.A.SquareTail.eventually_cost
#check Fawzi.A.SquareTail.eventually_cost_of_tendsto
#check Fawzi.A.SquareTail.cost_expansion
#check Fawzi.A.initial_form_zero
#check Fawzi.A.transverse_order
#check Fawzi.A.exclude_distant_competitors
#check Fawzi.A.gridCost_tendsto_zero
#check Fawzi.A.original_value_expansion
#check Fawzi.A.integer_value_expansion
#check Fawzi.isOpen_posDef_of_isSymm
#check Fawzi.continuous_affineMatrix
#check Fawzi.isSymm_affineMatrix
#check Fawzi.zero_mem_interior_spectrahedron
#check Fawzi.isClosed_spectrahedron
#check Fawzi.isCompact_spectrahedron_of_no_ray
#check Fawzi.eq_zero_of_posSemidef_trace_zero
#check Fawzi.body_of_trace_zero
#check Fawzi.trace_affine_mul
#check Fawzi.continuous_dualMap
#check Fawzi.convex_dualCut
#check Fawzi.convex_dualImage
#check Fawzi.bipolar_subset
#check Fawzi.hermitian_affine
#check Fawzi.polar_dualImage
#check Fawzi.polar_spectrahedron
#check Fawzi.dual_certificate
#check Fawzi.psd_factor
#check Fawzi.trace_psd_mul_factor_nonneg
#check Fawzi.trace_psd_mul_nonneg
#check Fawzi.complement_of_trace_zero
#check Fawzi.trace_pd_mul_pos
#check Fawzi.isCompact_dualCut
#check Fawzi.extend_derivation_etale
#check Fawzi.derivation_of_basis
#check Fawzi.derivation_of_independent
#check Fawzi.independent_in_field
#check Fawzi.exists_generic_derivations
#check Fawzi.derivation_matrix_product
#check Fawzi.derivation_tangent
#check Fawzi.impossible_generic_contact
#check Fawzi.dependent_of_contact
#check Fawzi.hasEquation_of_certificates
#check Fawzi.hasEquation_of_posDef
#check Fawzi.HasEquation.least
#check Fawzi.Verified.minimum
#check Fawzi.A.degreeOrig
#check Fawzi.A.degreeInt
#check Fawzi.A.verifiedOrig
#check Fawzi.A.verifiedInt
#check Fawzi.A.all_orders_original
#check Fawzi.A.all_orders_integer
#check Fawzi.support_attained
#check Fawzi.dotProduct_le_support
#check Fawzi.continuous_support
#check Fawzi.mem_polar_iff
#check Fawzi.frontier_polar_of_contact
#check Fawzi.mem_frontier_polar_iff
#check Fawzi.normalize_mem_frontier_polar

-- Fawzi.ABody
#print axioms Fawzi.A.bodyOrig
#print axioms Fawzi.A.bodyInt

-- Fawzi.AChartInt
#print axioms Fawzi.A.contactChart_int

-- Fawzi.AChartNorth
#print axioms Fawzi.A.dot_eOrig
#print axioms Fawzi.A.dot_fOrig
#print axioms Fawzi.A.mem_orig_lmi
#print axioms Fawzi.A.orig_top
#print axioms Fawzi.A.orig_top_unique
#print axioms Fawzi.A.origY_continuous
#print axioms Fawzi.A.orig_lambda_continuous
#print axioms Fawzi.A.orig_chart_limit
#print axioms Fawzi.A.orig_gridCost_limit

-- Fawzi.AChartOrig
#print axioms Fawzi.A.orig_lift
#print axioms Fawzi.A.orig_normalize
#print axioms Fawzi.A.orig_lift_cost
#print axioms Fawzi.A.contactChart_orig

-- Fawzi.ACircle
#print axioms Fawzi.A.circle_eval_arc
#print axioms Fawzi.A.circle_eval_gap
#print axioms Fawzi.A.circle_eval_reference
#print axioms Fawzi.A.circleDen_eventually_pos
#print axioms Fawzi.A.circle_not_isUnit
#print axioms Fawzi.A.remove_circle_factors
#print axioms Fawzi.A.eval_circleLift
#print axioms Fawzi.A.circle_remainder
#print axioms Fawzi.A.circle_dvd_of_reference_zero
#print axioms Fawzi.A.circle_reference_nonzero
#print axioms Fawzi.A.circle_expansion
#print axioms Fawzi.A.circle_cleared_reference
#print axioms Fawzi.A.circle_residual_degree
#print axioms Fawzi.A.degree_via_circle

-- Fawzi.ACircleRoute
#print axioms Fawzi.A.section_degree
#print axioms Fawzi.A.section_eval
#print axioms Fawzi.A.ambient_circle_order

-- Fawzi.ACompact
#print axioms Fawzi.A.bottom_zero
#print axioms Fawzi.A.no_ray_single_block
#print axioms Fawzi.A.no_ray_cost_blocks
#print axioms Fawzi.A.gridX_zero_forces_x
#print axioms Fawzi.A.gridH_injective
#print axioms Fawzi.A.gridH_zero_forces_coordinates
#print axioms Fawzi.A.pencilOrigH_no_ray
#print axioms Fawzi.A.pencilIntH_no_ray

-- Fawzi.AContact
#print axioms Fawzi.A.degree_of_contact

-- Fawzi.ACostBlocks
#print axioms Fawzi.A.diagBlocks_psd_iff
#print axioms Fawzi.A.diagBlocks_pd_iff
#print axioms Fawzi.A.oneBlock_scalar
#print axioms Fawzi.A.oneBlock_psd_iff
#print axioms Fawzi.A.oneBlock_pd_iff
#print axioms Fawzi.A.cost_pair_psd_iff
#print axioms Fawzi.A.gridLMI_one_iff

-- Fawzi.ADimension
#print axioms Fawzi.A.card_HCoord
#print axioms Fawzi.A.card_origCoord
#print axioms Fawzi.A.card_intCoord

-- Fawzi.AExpansion
#print axioms Fawzi.A.exists_expansion

-- Fawzi.AGrid
#print axioms Fawzi.A.gridEntry_next
#print axioms Fawzi.A.gridEntry_last
#print axioms Fawzi.A.gridLast_eq
#print axioms Fawzi.A.gridLabel_inj_right
#print axioms Fawzi.A.gridLabel_inj_left
#print axioms Fawzi.A.gridB_apply
#print axioms Fawzi.A.gridC_apply
#print axioms Fawzi.A.gridAt_square_sum
#print axioms Fawzi.A.gridU_square_sum
#print axioms Fawzi.A.gridEntry_add
#print axioms Fawzi.A.gridEntry_smul
#print axioms Fawzi.A.gridU_add
#print axioms Fawzi.A.gridU_smul

-- Fawzi.AGridError
#print axioms Fawzi.A.gridIndex_lt
#print axioms Fawzi.A.gridIndex_mono_left
#print axioms Fawzi.A.gridIndex_mono_right
#print axioms Fawzi.A.gridAt_abs_le
#print axioms Fawzi.A.gridLabel_later
#print axioms Fawzi.A.gridBC_apply
#print axioms Fawzi.A.gridBC_error
#print axioms Fawzi.A.gridCorrection_zero
#print axioms Fawzi.A.grid_cross_terms
#print axioms Fawzi.A.grid_error

-- Fawzi.AGridInteger
#print axioms Fawzi.A.pencilInt_integral
#print axioms Fawzi.A.directionsInt_integral

-- Fawzi.AGridTail
#print axioms Fawzi.A.squareTail_of_grid_cells
#print axioms Fawzi.A.gridChain_tendsto
#print axioms Fawzi.A.gridTolerance_nonneg
#print axioms Fawzi.A.gridTolerance_tendsto
#print axioms Fawzi.A.grid_zero_data
#print axioms Fawzi.A.grid_zero_cost

-- Fawzi.ALeading
#print axioms Fawzi.A.support_displacement_limit
#print axioms Fawzi.A.cost_along_parameter
#print axioms Fawzi.A.expansion_of_normalized_limit
#print axioms Fawzi.A.support_squeeze_limit
#print axioms Fawzi.A.contactChart_leading
#print axioms Fawzi.A.original_support_expansion
#print axioms Fawzi.A.integer_support_expansion

-- Fawzi.ALocal
#print axioms Fawzi.A.cone_cost_comparison
#print axioms Fawzi.A.residual_minimum

-- Fawzi.AMinimum
#print axioms Fawzi.A.grid_minimum

-- Fawzi.AOrder
#print axioms Fawzi.A.displacement_div_pow_tendsto_zero
#print axioms Fawzi.A.poly_div_pow_limit
#print axioms Fawzi.A.order_le_of_relation

-- Fawzi.APadding
#print axioms Fawzi.affineMatrix_pad
#print axioms Fawzi.spectrahedron_pad
#print axioms Fawzi.Verified.pad
#print axioms Fawzi.Verified.weaken
#print axioms Fawzi.A.origScale_bounds
#print axioms Fawzi.A.intScale_bounds
#print axioms Fawzi.A.uniform_of_target
#print axioms Fawzi.A.pad_original
#print axioms Fawzi.A.pad_integer
#print axioms Fawzi.A.pad_pencilInt_integral
#print axioms Fawzi.A.pad_directionsInt_integral

-- Fawzi.APencil
#print axioms Fawzi.A.card_gridIdx
#print axioms Fawzi.A.card_origIdx
#print axioms Fawzi.A.card_intIdx
#print axioms Fawzi.A.gridH_isSymm
#print axioms Fawzi.A.gridX_isSymm
#print axioms Fawzi.A.pencilOrigH_isSymm
#print axioms Fawzi.A.pencilIntH_isSymm
#print axioms Fawzi.A.gridH_zero
#print axioms Fawzi.A.gridH_add
#print axioms Fawzi.A.gridH_smul
#print axioms Fawzi.A.gridX_add
#print axioms Fawzi.A.gridX_smul
#print axioms Fawzi.A.gridX_zero
#print axioms Fawzi.A.gridH_exists
#print axioms Fawzi.A.gridLMI_add
#print axioms Fawzi.A.gridLMI_smul
#print axioms Fawzi.A.pencilOrigH_add
#print axioms Fawzi.A.pencilOrigH_smul
#print axioms Fawzi.A.pencilIntH_add
#print axioms Fawzi.A.pencilIntH_smul
#print axioms Fawzi.A.pencilOrigH_zero
#print axioms Fawzi.A.pencilIntH_zero
#print axioms Fawzi.A.pencilOrig_eq
#print axioms Fawzi.A.pencilInt_eq
#print axioms Fawzi.A.setOrig_eq
#print axioms Fawzi.A.setInt_eq
#print axioms Fawzi.A.realizationOrig
#print axioms Fawzi.A.realizationInt

-- Fawzi.APosDef
#print axioms Fawzi.A.posDef_exchange
#print axioms Fawzi.A.pencilInt_posDef
#print axioms Fawzi.A.gridShift_pos
#print axioms Fawzi.A.gridShift_cost
#print axioms Fawzi.A.pencilOrig_posDef

-- Fawzi.ASchur
#print axioms Fawzi.A.mainBlock_iff_schur
#print axioms Fawzi.A.schur_of_mainBlock
#print axioms Fawzi.A.mainBlock_of_zero_schur
#print axioms Fawzi.A.unit_of_zero_schur
#print axioms Fawzi.A.intertwine_of_zero_schur
#print axioms Fawzi.A.factor_of_zero_schur
#print axioms Fawzi.A.commute_of_zero_schur
#print axioms Fawzi.A.square_of_zero_schur
#print axioms Fawzi.A.trace_diagBlocks
#print axioms Fawzi.A.trace_gram
#print axioms Fawzi.A.equal_trace_of_factor
#print axioms Fawzi.A.cross_equation_of_square
#print axioms Fawzi.A.equal_trace_of_zero_schur
#print axioms Fawzi.A.block_squares_of_zero_schur
#print axioms Fawzi.A.half_trace_of_zero_schur
#print axioms Fawzi.A.cost_of_zero_schur

-- Fawzi.ASchurLocal
#print axioms Fawzi.A.intertwine_of_small_quadratic
#print axioms Fawzi.A.symmetric_of_small_zero_schur
#print axioms Fawzi.A.block_diagonal_of_small_zero_schur
#print axioms Fawzi.A.eventually_one_add_posDef
#print axioms Fawzi.A.eventually_zero_schur_structure

-- Fawzi.ASchurMinimum
#print axioms Fawzi.A.norm_le_trace_psd
#print axioms Fawzi.A.schur_strictFDerivAt
#print axioms Fawzi.A.trace_square_strictFDerivAt
#print axioms Fawzi.A.schur_minimum

-- Fawzi.ASupport
#print axioms Fawzi.A.displacement_bound
#print axioms Fawzi.A.supportGap_bound
#print axioms Fawzi.A.maximizing_tendsto
#print axioms Fawzi.A.projected_gap
#print axioms Fawzi.A.chart_gap
#print axioms Fawzi.A.contactChart_max
#print axioms Fawzi.A.direction_dot
#print axioms Fawzi.A.contactChart_support
#print axioms Fawzi.A.contactChart_arc

-- Fawzi.ATail
#print axioms Fawzi.A.abs_le_tailMaximum
#print axioms Fawzi.A.square_step
#print axioms Fawzi.A.SquareTail.dominates
#print axioms Fawzi.A.SquareTail.tailMaximum_eq
#print axioms Fawzi.A.SquareTail.step
#print axioms Fawzi.A.SquareTail.bound
#print axioms Fawzi.A.SquareTail.nonzero
#print axioms Fawzi.A.SquareTail.terminal
#print axioms Fawzi.A.SquareTail.ideal_bound
#print axioms Fawzi.A.SquareTail.leading_error
#print axioms Fawzi.A.SquareTail.cost
#print axioms Fawzi.A.SquareTail.cost_error
#print axioms Fawzi.A.SquareTail.local_sizes
#print axioms Fawzi.A.SquareTail.eventually_cost
#print axioms Fawzi.A.SquareTail.eventually_cost_of_tendsto
#print axioms Fawzi.A.SquareTail.cost_expansion

-- Fawzi.ATransverse
#print axioms Fawzi.A.initial_form_zero
#print axioms Fawzi.A.transverse_order

-- Fawzi.AValue
#print axioms Fawzi.A.exclude_distant_competitors
#print axioms Fawzi.A.gridCost_tendsto_zero
#print axioms Fawzi.A.original_value_expansion
#print axioms Fawzi.A.integer_value_expansion

-- Fawzi.Body
#print axioms Fawzi.isOpen_posDef_of_isSymm
#print axioms Fawzi.continuous_affineMatrix
#print axioms Fawzi.isSymm_affineMatrix
#print axioms Fawzi.zero_mem_interior_spectrahedron
#print axioms Fawzi.isClosed_spectrahedron
#print axioms Fawzi.isCompact_spectrahedron_of_no_ray
#print axioms Fawzi.eq_zero_of_posSemidef_trace_zero
#print axioms Fawzi.body_of_trace_zero

-- Fawzi.Dual
#print axioms Fawzi.trace_affine_mul
#print axioms Fawzi.continuous_dualMap
#print axioms Fawzi.convex_dualCut
#print axioms Fawzi.convex_dualImage
#print axioms Fawzi.bipolar_subset
#print axioms Fawzi.hermitian_affine
#print axioms Fawzi.polar_dualImage
#print axioms Fawzi.polar_spectrahedron
#print axioms Fawzi.dual_certificate

-- Fawzi.DualPSD
#print axioms Fawzi.psd_factor
#print axioms Fawzi.trace_psd_mul_factor_nonneg
#print axioms Fawzi.trace_psd_mul_nonneg
#print axioms Fawzi.complement_of_trace_zero
#print axioms Fawzi.trace_pd_mul_pos
#print axioms Fawzi.isCompact_dualCut

-- Fawzi.GenericPoint
#print axioms Fawzi.extend_derivation_etale
#print axioms Fawzi.derivation_of_basis
#print axioms Fawzi.derivation_of_independent
#print axioms Fawzi.independent_in_field
#print axioms Fawzi.exists_generic_derivations

-- Fawzi.KKTEquation
#print axioms Fawzi.derivation_matrix_product
#print axioms Fawzi.derivation_tangent
#print axioms Fawzi.impossible_generic_contact
#print axioms Fawzi.dependent_of_contact
#print axioms Fawzi.hasEquation_of_certificates
#print axioms Fawzi.hasEquation_of_posDef

-- Fawzi.Minimum
#print axioms Fawzi.HasEquation.least
#print axioms Fawzi.Verified.minimum

-- Fawzi.RouteA
#print axioms Fawzi.A.degreeOrig
#print axioms Fawzi.A.degreeInt
#print axioms Fawzi.A.verifiedOrig
#print axioms Fawzi.A.verifiedInt
#print axioms Fawzi.A.all_orders_original
#print axioms Fawzi.A.all_orders_integer

-- Fawzi.Support
#print axioms Fawzi.support_attained
#print axioms Fawzi.dotProduct_le_support
#print axioms Fawzi.continuous_support
#print axioms Fawzi.mem_polar_iff
#print axioms Fawzi.frontier_polar_of_contact
#print axioms Fawzi.mem_frontier_polar_iff
#print axioms Fawzi.normalize_mem_frontier_polar
