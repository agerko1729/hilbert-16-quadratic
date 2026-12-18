import AscendDuetProtection261
import AscendDuetRoom261

/-! On the ordinary weak sheet between the two critical
    ordinates the finite discriminant is absent except at the mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Shelf (room Site code)
variable {p : Params} {v : Site} {y : ℝ}

structure Zone (p : Params) : Prop extends LargerSide p where
  ample : 0<p.β
  floor : height p (base p)=0
  left_end : p.k<p.q*p.A
  room : 0<Shelf.room p p.A

structure Flat (p : Params) : Prop extends LargerSide p where
  focus : Focused p
  pure : Bautin.Sky.Pure (model p)
  room : 0<Shelf.room p p.A

theorem Focused.root (h : Focused p) : p.R p.A=0 := by
  have he := h.pole
  unfold Params.α at he
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (add_pos zero_lt_one h.range.1).ne')

theorem Flat.cold (h : Flat p) : ∃b,Cold p b := by
  obtain ⟨b,hb,hr,hs⟩ := pole_roots h.toLargerSide ((height_eq h.toLargerSide.hp).symm.trans (Focused.root h.focus))
    h.focus.amplitude
  refine ⟨b,h.toLargerSide,hb,sub_nonpos.mpr (hr.trans hb.A.symm).le,?_⟩
  rw [hs];exact lt_add_of_pos_right 1 (div_pos h.focus.amplitude (neg_pos.mpr h.theta))

theorem Flat.banks (h : Flat p) (hs : Shelf.tall p≤0) : ∃b,Banks p b (vertex p) := by
  obtain ⟨b,hb⟩ := h.cold
  have hg : B p*b.ρ*b.S≤p.A*J p := by
    unfold Shelf.tall at hs
    rw [←eq_one h.toLargerSide,(horizontal h.toLargerSide hb.repr 1).1,mul_one] at hs
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs (bounds h.toLargerSide).2.2.2.2)
  exact ⟨b,pure_well h.toLargerSide h.pure h.focus.zero h.pos,hb,pure_below h.toLargerSide h.pure hb.secondary,
    band h.toLargerSide hb.repr hg,h.focus.weak.le⟩

theorem Flat.bank (h : Flat p) (hc : Carry p) : ∃b,Banks p b (vertex p) := by
  obtain ⟨b,hb⟩ := h.cold
  exact ⟨b,hb.banks (pure_well h.toLargerSide h.pure h.focus.zero h.pos) h.focus.weak.le h.pure hc⟩

theorem Ready.zone (h : Ready p) (hg : 0≤score p) : Zone p := by
  obtain ⟨b,hb⟩ := h.bed
  exact ⟨hb.region,h.focus.amplitude,(height_eq hb.region.hp).symm.trans (Focused.root h.focus),
    (grade_lower hb h.focus hg).1,grade_room hb h.focus hg h.carry⟩

namespace Zone
variable (h : Zone p)
include h
theorem span : 1-p.q < p.A*(1+p.q) := by
  have hk := h.left_end
  unfold Params.k at hk
  linarith only [hk,h.pos]

theorem positive_N : 0<N p y := by
  have hq := h.left
  have hk := sub_pos.mpr h.right
  have hh := h.room
  unfold Shelf.room Params.k at hh
  have hr : 0<1+p.q-p.A*(1-p.q) := by linarith only [hh]
  have ha := h.span
  have he : 4*p.q*N p y =
      (1+p.q)*(2*p.q*y+(1-p.q)*(p.A-1))^2 +
        (1-p.q)*(1+p.q-p.A*(1-p.q))*(p.A*(1+p.q)-(1-p.q)) := by unfold N;ring
  apply pos_of_mul_pos_right _ (show 0≤4*p.q by positivity)
  rw [he];positivity

theorem flat : Flat p := by
  let w := h.toLargerSide
  obtain ⟨b,hb,hr,hS⟩ := pole_roots w h.floor h.ample
  have hs : 1<b.S := by rw [hS];exact lt_add_of_pos_right 1 (div_pos h.ample (neg_pos.mpr h.theta))
  have hc : Cold p b := ⟨w,hb,sub_nonpos.mpr (hr.trans hb.A.symm).le,hs⟩
  have hm {y : ℝ} (hy : -1≤y) (hz : y≠0) (he : p.R y=0) : y=p.A := by
    let W := (1+y)*N p y/(denominator p*y^2)+b.u*(y+b.S)
    have hv : 0<W := add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (show 0≤1+y by linarith) h.positive_N.le)
        (mul_nonneg (den_pos w).le (sq_nonneg _))) (mul_pos b.u_pos (by linarith))
    have he' : p.R y=(p.A-y)*W := by
      rw [decomposition w.hp hz,hb.correction_eq,hr]
      unfold W denominator Params.k
      ring
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (he'.symm.trans he)).resolve_right hv.ne')).symm
  have hd : FourCycles.Confinement.slope p p.A<0 := by
    have hv := curved hb w.theta.le w.pos.ne' (curve_right w.pos w.left w.right h.span.le le_rfl)
    rw [height_eq w.hp,h.floor] at hv
    exact neg_of_mul_neg_right hv w.pos.le
  have hp : Bautin.Sky.Pure (model p) := by
    intro x hx
    rw [←evalu] at hx
    obtain ⟨hy,_,he,hv,_⟩ := axis_zero w hx
    rw [←determinant,hv]
    rcases lt_or_ge x.2 (-1) with hy'|hy'
    · exact mul_pos (by linarith) (hc.negative hy' he)
    rw [hm hy' hy he]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos w.pos) hd
  refine ⟨w,?_,hp,h.room⟩
  rw [←Shelf.recover p] at w hp ⊢
  exact Shelf.focus w (by rw [Shelf.recover];exact h.ample) hp h.floor

end Zone
end Chambers.Ascend.Duets
