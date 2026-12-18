import BinestFlux261

/-! At a putative loss of the sign of P, the divergence of
the perturbed field depends only on the ordinate. Its radial
flux would increase along the original periodic orbit. This
also excludes loss of the sign at the double weak endpoint. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine
variable {w : Data} {K : Set Plane}

theorem off_line (h : w.Roots) (hc : Circle w.wall w.a K) : ∃ p ∈ K, w.L p ≠ 0 := by
  obtain ⟨p,hp,he⟩ := Collar.meet hc.around (v:=(1,0)) (by simp)
  have hy : p.2 = w.a.2 := by simpa [wedge,sub_eq_zero] using he
  refine ⟨p,hp,fun hn => ?_⟩
  have hh := w.l_mark h.A.ne'
  unfold L at hn hh
  rw [hy] at hn
  have ht : p=w.a := Prod.ext (by linarith only [hn,hh]) hy
  exact hc.around.1 (ht ▸ hp)

theorem flux_block (h : w.Roots) (hq : w.q < 0) (hc : Circle w.wall w.a K)
    {c : ℝ} (he : w.P+c*w.B=0) (ht : 0 ≤ w.P*w.eta c) (hn : w.P ≠ 0) : False := by
  have hmul : 0 < w.P*w.q*c := by
    apply pos_of_mul_pos_left _ h.B.le
    have h' : c*w.B= -w.P := by linarith only [he]
    rw [mul_assoc,h']
    linarith only [mul_neg_of_neg_of_pos hq (sq_pos_of_ne_zero hn)]
  have ha := (w.sides h).1
  have hform (p : Plane) (hy : 0<p.2) : 0 ≤ w.P*tr (w.alt c) p := by
    rw [divergence,he,zero_mul,zero_add,←mul_assoc]
    exact mul_nonneg ht (add_pos zero_lt_one (mul_pos h.B hy)).le
  have hx (p : Plane) (hp : p ∈ K) :
      0 ≤ w.P*rate (w.alt c) w.a p (vel w.wall p) ∧
      (w.L p ≠ 0 → 0 < w.P*rate (w.alt c) w.a p (vel w.wall p)) := by
    have hy := hc.positive (w.rectangular _) one_ne_zero ha (in_disk hp)
    have hs := hc.turn hp
    rw [show (jac w.wall w.a).1.2=w.a.2 by simp [wall,jac,form,Chart.rect]] at hs
    have hturn := pos_of_mul_pos_right hs ha.le
    have hu : 0 ≤ w.P*(tr (w.alt c) w.a+2*tr (w.alt c) p)*wedge (p-w.a) (vel w.wall p) :=
      mul_nonneg (by linarith only [hform _ ha,hform _ hy]) hturn.le
    have hv := mul_pos (mul_pos hmul (add_pos zero_lt_one (mul_pos h.B hy))) (guarded h hq hc hp)
    unfold rate
    rw [alt_cross]
    constructor
    · linarith only [hu,mul_nonneg hv.le (sq_nonneg (w.L p))]
    intro hn'
    linarith only [hu,mul_pos hv (sq_pos_of_ne_zero hn')]
  obtain ⟨p,hp,he'⟩ := off_line h hc
  exact ((hx p hp).2 he').ne' (hc.flat (fun q hq' => (hx q hq').1) p hp)

theorem Band.margin (h : w.Band w.right) (hq : w.q < 0) : 0 < w.P*(w.P+w.target*w.B) := by
  have hu := h.valid.roots
  have hn := left_ne_zero_of_mul h.valid.orient.ne'
  rcases h.l with hl|⟨K,hK,hp⟩
  · rw [field_trace,rateL _ hu.A.ne',div_eq_zero_iff] at hl
    have hh := hl.resolve_right hu.A.ne'
    unfold left right at hh
    have ht : (w.A+w.B)*w.drift=0 := by unfold drift;linarith only [hh]
    have he := (mul_eq_zero.mp ht).resolve_left (add_pos hu.A hu.B).ne'
    simp only [target,he,zero_div,zero_mul,add_zero]
    exact mul_self_pos.mpr hn
  by_contra! hs
  let c := -w.P/w.B
  have hc : c*w.B = -w.P := div_mul_cancel₀ _ hu.B.ne'
  have ht : 0 ≤ w.P*w.eta c := by
    apply nonneg_of_mul_nonneg_left _ hu.B
    rw [eta,←hu.target]
    have he : w.P*(c*w.W-w.target*w.W)*w.B= -w.W*(w.P*(w.P+w.target*w.B)) := by
      linear_combination w.P*w.W*hc
    rw [he]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hu.W.le) hs
  exact flux_block hu hq ⟨hK,hp,(w.poles hu _).1⟩ (by rw [hc,add_neg_cancel]) ht hn
end Chambers.Binest.Data
