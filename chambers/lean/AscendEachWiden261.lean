import AscendEachPlane261

/-! At fixed initial gap widening the short side
    preserves both the restoring sign and the trapping sign. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin.Sky (res Flight g dip off railB)
variable {x : U} {p r : Params} {a d t : ℝ} {b : FourCycles.Positive.Profile}

def head (p : Params) (a t : ℝ) :=
  (1+a*t)*(p.q*(1+p.q)*a*t^2+p.k*(a-1)*(1+p.q)*t+p.k*p.q)
def leg (p : Params) (a d t : ℝ) := product p+(a-1-d)*t-a*t^2

theorem Plank.leg (h : Plank p b) (t : ℝ) :
    p.A*OneEach.leg p p.A (depth p) t=(b.ρ-p.A*t)*(b.S+p.A*t) := by
  unfold OneEach.leg
  rw [h.delta]
  linear_combination h.prod

theorem Plank.leg_pos (h : Plank p b) (ht : t∈Ioo 0 1) :
    0<OneEach.leg p p.A (depth p) t := by
  apply pos_of_mul_pos_right _ h.band.pos.le
  rw [h.leg t]
  exact mul_pos (sub_pos.mpr ((mul_lt_of_lt_one_right h.band.pos ht.2).trans_le h.upper))
    (add_pos b.S_pos (mul_pos h.band.pos ht.1))

theorem Plank.force (h : Plank p b) (ht : 0<t) :
    p.R (p.A*t)=(1-t)*head p p.A t / (denominator p*t^2)+(-p.θ)*(p.A*OneEach.leg p p.A (depth p) t) := by
  have ha := h.band.pos
  have hd := den_pos h.band.toLargerSide
  rw [decomposition h.band.toLargerSide.hp (mul_pos ha ht).ne',h.correction_eq,h.leg t,←h.u_eq]
  change _/(denominator p*(p.A*t)^2)-_=_
  field_simp
  unfold N head Params.k;ring

theorem head_le (w : LargerSide p) (ha : p.A≤a) (ht : t∈Ioo 0 1) : head p p.A t≤head p a t := by
  have hq := w.left
  have hk := left_k w
  have hu := sub_pos.mpr ht.2
  have hv := ht.1
  have hp := w.pos
  have hn := w.pos.trans_le ha
  have hs := sub_nonneg.mpr ha
  apply sub_nonneg.mp
  rw [show head p a t-head p p.A t=(a-p.A)*t*((1+p.q)*
    (p.q*t+p.k*(1-t)+(p.q*t+p.k)*(a+p.A)*t)+p.k*p.q) by unfold head;ring]
  positivity

theorem leg_le (ha : p.A≤a) (hd : d≤depth p) (ht : t∈Ioo 0 1) :
    leg p p.A (depth p) t≤leg p a d t := by
  unfold leg
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)),
    mul_le_mul_of_nonneg_right hd ht.1.le]

theorem widen (h : Strong p) (w : Close x (fit p (place p a d))) (ha : p.A≤a) (hd : d≤depth p) :
    Short (fit p (place p a d)) := by
  intro y hy
  let r := fit p (place p a d)
  let t := y/a
  have hn := h.pos.trans_le ha
  have ht : t∈Ioo 0 1 := ⟨div_pos hy.1 hn,(div_lt_one hn).mpr hy.2⟩
  have hz : r.A*t=y := mul_div_cancel₀ _ hn.ne'
  obtain ⟨b,hb⟩ := h.plank
  obtain ⟨c,hc⟩ := w.plank
  obtain ⟨he,hP⟩ := geometry hc
  have h₁ : leg r r.A (depth r) t=leg p a d t := by
    unfold leg
    rw [he,hP];rfl
  have h₂ := h.below ⟨mul_pos h.pos ht.1,(mul_lt_of_lt_one_right h.pos ht.2).le⟩
  apply lt_of_lt_of_le h₂
  rw [←hz,hb.force ht.1,hc.force ht.1,h₁]
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (head_le h.toLargerSide ha ht) (sub_nonneg.mpr ht.2.le))
      (mul_nonneg (den_pos h.toLargerSide).le (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (mul_le_mul ha (leg_le ha hd ht) (hb.leg_pos ht).le hn.le) (neg_nonneg.mpr h.theta.le))

theorem expand_flight (h : Strong p) (w : Close x (fit p (place p a d))) (ha : p.A≤a)
    (hf : opening (fit p (place p a d))<opening p) : ¬Nonempty (Flight (fit p (place p a d))) := by
  rintro ⟨u⟩
  let r := fit p (place p a d)
  have hq := h.left
  let s := rail₀ p
  obtain ⟨b,hb⟩ := h.plank
  obtain ⟨c,hc⟩ := w.plank
  have he : rail₀ r=s := by
    unfold rail₀ s
    rw [level_eq (r:=p) w.side rfl rfl (geometry hc).2]
    rfl
  have h₀ : res r s 0=0 := by rw [←he];exact hc.at_zero
  have h₁ : railB r s<railB p s := by
    have hh : flow r<flow p := by rw [hc.flow,hb.flow];exact mul_lt_mul_of_pos_left hf (neg_pos.mpr h.theta)
    simpa only [flow,he] using hh
  apply h.unfenced
  refine ⟨⟨h.toLargerSide,r,rfl,rfl,u,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩⟩
  intro y hy
  let m := u.tangent y
  have hv := (w.band.start u).2
  have hs : s≤m := he.symm.trans_le ((hc.first u).symm.trans_le (u.tangent_over hv hy))
  have hj : 0<J p := zero_lt_one.trans (bounds h.toLargerSide).2.2.1
  have hk : 0≤r.A-p.A := sub_nonneg.mpr ha
  have ht := sub_nonneg.mpr hs
  have hw : Flight.run p m y≤Flight.run r m y := by
    apply sub_nonneg.mp
    rw [show Flight.run r m y-Flight.run p m y=(r.A-p.A)/(1+2*p.q)*(y+p.q/(1+p.q)) by
      simp only [Flight.run,dip,off,g,show r.q=p.q from rfl];field_simp;ring]
    positivity
  have hz : u.ratioTerm y*Flight.run r m y=res r m y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hw (u.ratio_nonneg hv hy)).trans_eq hz) ?_
  apply sub_pos.mp
  have hm : res p m y-res r m y=(railB p s-railB r s)*y+
      (r.A-p.A)/(1+2*p.q)*(2*y+J p)*(m-s)+res p s 0-res r s 0 := by
    simp only [res,railB,dip,off,g,J,Params.k,show r.q=p.q from rfl,show r.C=p.C from rfl]
    field_simp;ring
  rw [hm,hb.at_zero,h₀,add_zero,sub_zero]
  have := sub_pos.mpr h₁
  positivity

end Chambers.Ascend.Duets.OneEach