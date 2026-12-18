import DuplexPortHeight261

/-! Convexity of the projected repelling sheet, by
intersection of angular and scalar half spaces. -/
open Set
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Two (Bay model)
open Ascend (score)
variable {p q : Params} {a b t : ℝ}
def blend (t a b : ℝ) := (1-t)*a+t*b
def mix (p q : Params) (t : ℝ) : Params :=
  ⟨blend t p.q q.q,blend t p.C q.C,blend t p.A q.A,blend t p.e q.e,blend t p.j q.j⟩
@[simp] theorem mix_left (p q : Params) : mix p q 0=p := by simp [mix,blend]
@[simp] theorem mix_right (p q : Params) : mix p q 1=q := by simp [mix,blend]
theorem bright (ht : t∈Icc 0 1) (ha : 0<a) (hb : 0<b) : 0<blend t a b := by
  rcases ht.1.eq_or_lt with rfl|hp
  · simpa [blend]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hp hb)
theorem viewport (h : Bay p) (hi : p.k<p.q*p.A) (u : ℝ) : 0<p.q*u^2-2*u+1+p.A := by
  unfold Params.k at hi
  have he : 0<p.q*(p.q*u^2-2*u+1+p.A) := by nlinarith only [hi,sq_nonneg (p.q*u-1)]
  exact pos_of_mul_pos_right he h.q.le
theorem blended (h : Bay p) (g : Bay q) (hi : p.k<p.q*p.A) (hj : q.k<q.q*q.A)
    (ht : t∈Icc 0 1) : Bay (mix p q t) ∧ (mix p q t).k<(mix p q t).q*(mix p q t).A := by
  let r := mix p q t
  have ha : 0<r.q := bright ht h.q g.q
  have hb : 0<r.k := by
    rw [show r.k=blend t p.k q.k by unfold r Params.k mix blend;ring]
    exact bright ht h.k g.k
  have hc : 0<r.A := bright ht h.A g.A
  have hd (u : ℝ) : r.C+u-r.k*u^2<0 := by
    apply neg_pos.mp
    rw [show -(r.C+u-r.k*u^2)=blend t (-(p.C+u-p.k*u^2)) (-(q.C+u-q.k*u^2)) by
      unfold r Params.k mix blend;ring]
    exact bright ht (neg_pos.mpr (h.ascend.base_neg _)) (neg_pos.mpr (g.ascend.base_neg _))
  have he (u : ℝ) : 0<r.q*u^2-2*u+1+r.A := by
    rw [show r.q*u^2-2*u+1+r.A=blend t (p.q*u^2-2*u+1+p.A) (q.q*u^2-2*u+1+q.A) by
      unfold r mix blend;ring]
    exact bright ht (viewport h hi _) (viewport g hj _)
  have hf := hd (1/(2*r.k))
  have hg := he (1/r.q)
  field_simp at hf hg
  refine ⟨⟨ha,hb,hc,?_⟩,?_⟩
  · change 1+4*r.k*r.C<0
    linarith only [hf]
  change 1-r.q<r.q*r.A
  linarith only [hg]

theorem blend_reg {r : ℝ → Params} (h : Bay (r t)) (hi : (r t).k<(r t).q*(r t).A)
    (hq : ContinuousAt (fun s => (r s).q) t) (hc : ContinuousAt (fun s => (r s).C) t)
    (ha : ContinuousAt (fun s => (r s).A) t) (e : ℝ) :
    ContinuousAt (fun s => model (deep (r s) e)) t := by
  have hh := h.range.2.2.2
  have hk : ContinuousAt (fun s => (r s).k) t := continuousAt_const.sub hq
  have ht : ContinuousAt (fun s => (r s).t) t :=
    (continuousAt_const.add (continuousAt_const.mul hq)).inv₀ hh
  have hv : ContinuousAt (fun s => (r s).θ) t := by
    unfold Params.θ;fun_prop (disch:=exact mul_ne_zero h.k.ne' (pow_ne_zero _ hh))
  have hd : 4*sqLead (r t)≠0 := by
    unfold sqLead;have := h.q;have := h.A;have := h.t;positivity
  have hcost : ContinuousAt (fun s => cost (r s)) t := by
    unfold cost sqLead sqMiddle;fun_prop (disch:=exact hd)
  have hneed : ContinuousAt (fun s => need (r s)) t := by
    unfold need;fun_prop (disch:=exact (sub_pos.mpr hi).ne')
  have hf : ContinuousAt (fun s => floor (r s)) t := by unfold floor;fun_prop
  unfold model Two.asRaw Offset.Raw.make deep Ascend.sheet Ascend.liftSheet Ascend.ceiling Ascend.fit
  fun_prop (disch:=exact hh)

theorem cover_surface (h : Wall p) (hg : Ready p) (hn : 0≤score p)
    (h' : Wall q) (hg' : Ready q) (hn' : 0≤score q) :
    JoinedIn surface (model p) (model q) := by
  let e := min p.e q.e
  let v := fun x => deep (mix p q x) e
  have hb (x : ℝ) (hx : x∈Icc 0 1) := blended h.bay h'.bay (h.index hn) (h'.index hn') hx
  have hc : ContinuousOn (fun x => model (v x)) (Icc 0 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply blend_reg (r:=mix p q) (hb x hx).1 (hb x hx).2 <;> unfold mix blend <;> fun_prop
  have hw := line zero_le_one hc (fun x hx => by
    obtain ⟨a,ha⟩ := low (hb x hx).1 (hb x hx).2 e
    exact ⟨a,a.first (a.gt.mpr ha)⟩)
  simp only [v,mix_left,mix_right] at hw
  exact ((h.deep hg hn (min_le_left _ _)).trans hw).trans (h'.deep hg' hn' (min_le_right _ _)).symm
end Chambers.Fence.Port