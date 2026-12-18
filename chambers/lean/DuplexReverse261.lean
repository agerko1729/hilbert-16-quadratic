import DuplexCrossed261
import BautinExchange261

/-! Symmetry and the positive-degree two-zero component
of two occupied strong marks in opposite stability. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open Chambers.Affine Chambers.Fence.Fact
open FourCycles (Params)
variable {u : Shape} {p : Params} {f g : Coeff} {b : ℝ}
theorem sphere_reverse (f : Coeff) : sphereOrbits f⊆sphereOrbits (-f) := by
  rintro _ ⟨z,T,hz,rfl⟩
  have hh := hz.reverse
  rw [neg_one_smul] at hh
  refine ⟨_,_,hh,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu⟩;exact ⟨T-u,hu⟩
  rintro ⟨u,hu⟩
  exact ⟨T-u,by simpa using hu⟩

theorem reverse_few (hf : f∈U) (hc : (field f).cycles.encard<4) : (field (-f)).cycles.encard<4 := by
  rw [←sphere_count_eq (nonneutral ((neg_U _).mpr hf))]
  rw [←sphere_count_eq (nonneutral hf)] at hc
  have ht := sphere_reverse (-f)
  rw [neg_neg] at ht
  exact (encard_mono ht).trans_lt hc

theorem seed_reverse : JoinedIn U (-(seed.F 2)) (seed.F 2) := by
  let M : Matrix2 := ((-1,0),(0,-1))
  have hd : 0<determinant M := by norm_num [determinant,wedge,M]
  have hp : Pushes M 0 (seed.F 2) (-(seed.F 2)) := by
    refine ⟨hd.ne',?_⟩
    intro z
    simp only [ext_apply,pairH,smul_zero,add_zero]
    ext <;> simp [M,hom,act,Shape.F,seed,Shape.curve,Shape.d,Offset.Raw.make] <;> ring
  exact (hp.joined hd ((on (by norm_num)).low (by norm_num [seed]))).symm

theorem reversed {f : Coeff} (hh : Dual.Tied.Access (reflect (-f)) (2,-1,-2)) :
    Dual.Tied.Access (reflect f) (2,-1,-2) := by
  have hv := orient_joined (true,false) (hh.join origin)
  change JoinedIn U (-(reflect (-f))) (-(reflect (seed.F 2))) at hv
  rw [reflect_neg,neg_neg,←reflect_neg] at hv
  exact origin.prepend (hv.trans (orient_joined (false,true) seed_reverse))

theorem Hub.access (h : Hub p) (hu : model p∈U) (hc : (field (model p)).cycles.encard<4) :
    Reached p := by
  rcases lt_trichotomy 0 (diff p) with ha|ha|ha
  · exact h.first ha hu hc
  · exact h.balanced ha.symm
  have hd : 0<diff p.flipped := by rw [flip_diff h.toBay];exact div_pos (neg_pos.mpr ha) h.A
  have hrot := Bautin.Sky.exchange_push h.toBay.range
  have hm : 0<determinant (Bautin.Sky.exchange p) := by
    have hh := div_neg_of_neg_of_pos (show (-1:ℝ)<0 by norm_num) h.A
    simpa [Bautin.Sky.exchange,determinant,wedge] using mul_pos_of_neg_of_neg hh hh
  have he := joined_scale ((neg_U _).mpr hu) (one_div_pos.mpr h.A)
  rw [smul_neg,←neg_smul,←neg_div] at he
  have hp : JoinedIn U (-model p) (model p.flipped) := he.trans (hrot.joined hm he.target_mem)
  have hv := h.flip.first hd hp.target_mem (Crest.few hp (reverse_few hu hc))
  exact reversed (hv.prepend (orient_joined (false,true) hp))

theorem Active.reached (h : Active u b) (hu : u.F b∈U) (hc : (field (u.F b)).cycles.encard<4) :
    Dual.Tied.Access (reflect (u.F b)) (2,-1,-2) := by
  obtain ⟨p,hp,_,hv⟩ := h.normal hu
  exact (hp.access hv.target_mem (Crest.few hv hc)).prepend (orient_joined (false,true) hv)
end Chambers.Fence.Two