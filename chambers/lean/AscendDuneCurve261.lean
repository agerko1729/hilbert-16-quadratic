/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.StableProgress
import FourCycles.StablePowerSecant
import FourCycles.WeakMatch
import FourCycles.GlobalHeight
import FourCycles.StableEndpoint
import FourCycles.RegularNests

/-!
Zero-trace curvature in the opposite-root positive chart.
The order of the two wings is reversed with respect to WeakMatch.
We use the power secant theorem of agerko1729/hilbert-16-quadratic
at 6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/

open Set Filter FourCycles FourCycles.One.Stable FourCycles.Saddle
open scoped Topology
noncomputable section
namespace ChamberInputs.Joined

variable {p : Params} {b c : ℝ}
variable (w : Power.Range p b c) (hb : p.A < b)
variable (hz : p.α = 0)

include w in
private theorem right_mem {y : ℝ} (hy : p.A < y) (h : 0 < Power.ζ p.A b c y) :
    y ∈ Ioo b c := by
  have hpos := w.H.1.trans hy
  unfold Power.ζ at h
  have hm := pos_of_mul_pos_right h (by positivity : 0 ≤ y^2/(1+y)^3)
  rcases mul_pos_iff.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp hm) with hp|hn
  · exact ⟨sub_pos.mp hp.1,sub_pos.mp hp.2⟩
  linarith only [w.bc,hn.1,hn.2]

include w hz in
private theorem form {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    slope p y = p.γ - cf p * Power.ζ p.A b c y := by
  rw [w.formula hy ha,hz,zero_mul,zero_mul,sub_zero]

include w hb in
private theorem increasing : StrictMonoOn (Power.ζ p.A b c) (Ioo 0 p.A) := by
  let s := w.rows hb.le
  have hd (x : ℝ) (hx : x ∈ Ioo 0 p.A) := Power.zeta_d hx.1 hx.2.ne
    (hx.2.trans hb).ne (hx.2.trans w.ac).ne
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro x hx
  rw [(hd x hx).deriv]
  exact mul_pos (s.zleft hx) (div_pos (s.left x hx).1 hx.1)

include w in
private theorem left_anti : StrictAntiOn (left p) (Ioi 0) := by
  intro i hi j hj hij
  obtain ⟨hl,hlA,hli,_⟩ := all_left w.H w.q w.k hi
  obtain ⟨hn,hnA,hnj,_⟩ := all_left w.H w.q w.k hj
  exact ((height_anti p w.H).lt_iff_gt ⟨hl,hlA.le⟩ ⟨hn,hnA.le⟩).mp
    (hli.trans_lt (hij.trans_eq hnj.symm))

include w in
private theorem right_mono : StrictMonoOn (right p) (Ioi 0) := by
  intro i hi j hj hij
  obtain ⟨hu,hui,_⟩ := all_right w.H w.q w.k hi
  obtain ⟨hv,hvj,_⟩ := all_right w.H w.q w.k hj
  exact ((height_mono p w.H).lt_iff_lt hu.le hv.le).mp
    (hui.trans_lt (hij.trans_eq hvj.symm))

include w hb hz in
private theorem left_low {t : ℝ} (ht : 0 < t) : slope p (left p t) < p.γ := by
  obtain ⟨h₀,h₁,_⟩ := all_left w.H w.q w.k ht
  rw [form w hz h₀ h₁.ne]
  exact sub_lt_self _ (mul_pos w.cfpos ((w.rows hb.le).zleft ⟨h₀,h₁⟩))

include w hb hz in
private theorem left_rises : MonotoneOn (slope p ∘ left p) (Ioi 0) := by
  intro i hi j hj hij
  obtain ⟨hu,hu',_⟩ := all_left w.H w.q w.k hi
  obtain ⟨hv,hv',_⟩ := all_left w.H w.q w.k hj
  simp only [Function.comp_apply,form w hz hu hu'.ne,form w hz hv hv'.ne]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ w.cfpos.le
  exact (increasing w hb).monotoneOn ⟨hv,hv'⟩ ⟨hu,hu'⟩
    ((left_anti w).antitoneOn hi hj hij)

include w hb in
private theorem line {ν i j k a d f : ℝ}
    (hν : 0 < ν) (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (ha : 0 < a) (h1 : j-i = ν*(d-a)) (h2 : k-j = ν*(f-d))
    (h0 : Power.ζ p.A b c (left p a) < Power.ζ p.A b c (right p i))
    (hm : Power.ζ p.A b c (right p j) ≤ Power.ζ p.A b c (left p d)) :
    Power.ζ p.A b c (right p k) < Power.ζ p.A b c (left p f) := by
  let X := fun t : ℝ => a+ν⁻¹*(t-i)
  let Z := Power.ζ p.A b c
  let G := fun t : ℝ => Z (left p (X t)) - Z (right p t)
  have hd : X j = d := by unfold X;rw [h1,←mul_assoc,inv_mul_cancel₀ hν.ne',one_mul];ring
  have hf : X k = f := by
    have h3 : k-i = ν*(f-a) := by linarith only [h1,h2]
    unfold X;rw [h3,←mul_assoc,inv_mul_cancel₀ hν.ne',one_mul];ring
  have hD (t : ℝ) : HasDerivAt X ν⁻¹ t := by
    convert! (((hasDerivAt_id' t).sub_const i).const_mul ν⁻¹).const_add a using 1
    ring
  have hA (t : ℝ) (ht : t ∈ Icc j k) : a < X t :=
    lt_add_of_pos_right _ (mul_pos (inv_pos.mpr hν) (sub_pos.mpr (hij.trans_le ht.1)))
  have hdiff (t : ℝ) (ht : t ∈ Icc j k) : DifferentiableAt ℝ G t := by
    obtain ⟨hx,hxA,_,hx'⟩ := all_left w.H w.q w.k (ha.trans (hA t ht))
    obtain ⟨hy,_,hy'⟩ := all_right w.H w.q w.k ((hi.trans hij).trans_le ht.1)
    exact ((Power.zeta_diff (b := b) (c := c) hx hxA.ne).comp t
      (hx'.comp t (hD t)).differentiableAt).sub
      ((Power.zeta_diff (b := b) (c := c) (w.H.1.trans hy) hy.ne').comp t hy'.differentiableAt)
  have hcross (t : ℝ) (ht : t ∈ Icc j k) (he : G t = 0) : 0 < deriv G t := by
    have ht' := (hi.trans hij).trans_le ht.1
    have hax := hA t ht
    obtain ⟨hx,hxA,hxt,hx'⟩ := all_left w.H w.q w.k (ha.trans hax)
    obtain ⟨hy,hyt,hy'⟩ := all_right w.H w.q w.k ht'
    obtain ⟨hu,huA,hua,_⟩ := all_left w.H w.q w.k ha
    obtain ⟨hv,hvi,_⟩ := all_right w.H w.q w.k hi
    have hxu := left_anti w ha (ha.trans hax) hax
    have hvy := right_mono w hi ht' (hij.trans_le ht.1)
    let rows := w.rows hb.le
    have heq : Z (left p (X t)) = Z (right p t) := sub_eq_zero.mp he
    have hu' := rows.zleft ⟨hu,huA⟩
    have hxZ := rows.zleft ⟨hx,hxA⟩
    have hvbc := right_mem w hv (hu'.trans h0)
    have hybc := right_mem w hy (hxZ.trans_eq heq)
    have htH : ν⁻¹*(height p (right p t)-height p (right p i)) ≤
        height p (left p (X t))-height p (left p a) := by
      rw [hyt,hvi,hxt,hua]
      unfold X
      linarith
    have cmp := (rows.comparison (inv_pos.mpr hν) ⟨hx,hxA⟩ hybc ⟨hxu,huA⟩
      ⟨hvbc.1,hvy⟩ htH h0 heq.ge).2
    have hy₀ := w.H.1.trans hy
    have dx := (Power.zeta_d hx hxA.ne (hxA.trans hb).ne (hxA.trans w.ac).ne).comp t
      (hx'.comp t (hD t))
    have dy := (Power.zeta_d hy₀ hy.ne' hybc.1.ne' hybc.2.ne).comp t hy'
    have hh : deriv G t = Z (left p (X t)) *
        (ν⁻¹*(Power.rate p (left p (X t))*Power.J p.A b c (left p (X t))) -
          Power.rate p (right p t)*Power.J p.A b c (right p t)) := by
      change deriv (Z ∘ (left p ∘ X) - Z ∘ right p) t = _
      unfold Z at heq ⊢
      rw [(dx.sub dy).deriv,←heq]
      unfold Power.rate
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [hh,Power.rate_left p hx,Power.rate_right p hy₀]
    exact mul_pos hxZ (by linarith only [cmp])
  have hleft : 0 ≤ G j := by unfold G;rw [hd];exact sub_nonneg.mpr hm
  have hright := Excursion.upcross hjk hdiff hcross hleft
  unfold G at hright
  rw [hf] at hright
  exact sub_pos.mp hright

include w hb hz in
private theorem lines {l n r : ℝ} (v : Waves p l n r) : v.e.Lines v.i := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [v.se,Function.comp_apply]
    exact ((left_low w hb hz hx.1).trans (p.gamma_lt_quarter w.H.2.2.2)).le
  · rw [v.se]
    exact (left_rises w hb hz).mono Ioc_subset_Ioi_self
  intro ν i j k a d f hν hi hij hjk _ ha had hdf _ h1 h2 h0 hm
  have hL (x : ℝ) (hx : 0 < x) :
      v.e.S x = p.γ - cf p*Power.ζ p.A b c (left p x) := by
    obtain ⟨hl,hlA,_⟩ := all_left w.H w.q w.k hx
    rw [v.se,Function.comp_apply,form w hz hl hlA.ne]
  have hR (x : ℝ) (hx : 0 < x) :
      v.i.S x = p.γ - cf p*Power.ζ p.A b c (right p x) := by
    obtain ⟨hA,_⟩ := all_right w.H w.q w.k hx
    rw [v.si,Function.comp_apply,form w hz (w.H.1.trans hA) hA.ne']
  rw [hL a ha,hR i hi,sub_lt_sub_iff_left,mul_lt_mul_iff_right₀ w.cfpos] at h0
  rw [hL d (ha.trans had),hR j (hi.trans hij),sub_le_sub_iff_left,
    mul_le_mul_iff_right₀ w.cfpos] at hm
  rw [hL f (ha.trans (had.trans hdf)),hR k (hi.trans (hij.trans hjk)),
    sub_lt_sub_iff_left,mul_lt_mul_iff_right₀ w.cfpos]
  exact line w hb hν hi hij hjk ha h1 h2 h0 hm

include w hb hz in
private theorem response {m : Plane} {r : ℝ} (d : RayData p w.H m r)
    (hn : deriv (rayReturn p.field m) r = 1) :
    d.o.curve.T d.time < d.i.curve.T d.time := by
  have hq : p.q ≠ -1 := by linarith only [w.q]
  let a := d.waves hq hn
  have ht := d.duration hn
  have hm := d.s.o.landing.trans d.s.i.landing.symm
  have hl := lines w hb hz a
  have hs : a.i.z d.time = a.e.z d.time := by
    rw [a.i.ratio _ (right_mem_Ioc.mpr a.rpos),a.e.ratio _ (right_mem_Ioc.mpr a.rpos),
      a.plus,a.minus]
  have hlo : 0 < (Measure.lower p).y d.i.v.h := d.low_eq.symm ▸ d.v.rows.low
  have hσL : Tendsto a.e.σ (𝓝[<] d.time) (𝓝 (Measure.sigma p d.v.E (d.s.i.M d.v.E))) := by
    change Tendsto d.i.v.σ _ _
    apply Measure.sigma_lim d.i w.H rfl rfl hq hz
    intro x hx
    obtain ⟨h₀,h₁⟩ := Measure.low_row d.i hlo (Ioo_subset_Ioc_self hx)
    exact ⟨h₀,h₁.ne⟩
  have hσR : Tendsto a.i.σ (𝓝[<] d.time) (𝓝 (Measure.sigma p d.v.E (d.s.i.M d.v.E))) := by
    change Tendsto d.o.v.σ _ _
    rw [ht,←hm]
    apply Measure.sigma_lim d.o w.H rfl rfl hq hz
    intro x hx
    have hy := Measure.high_row d.o (Ioo_subset_Ioc_self hx)
    exact ⟨w.H.1.trans hy,hy.ne'⟩
  have htop : 0 < a.e.U 0 := by
    rw [a.he]
    exact height_pos p w.H d.v.rows.low d.v.middle.1.ne
  have hgap : 0 < p.γ-a.e.S (a.e.U 0) := by
    rw [a.se,Function.comp_apply,sub_pos]
    exact left_low w hb hz htop
  have hdr : Tendsto d.o.y (𝓝[<] d.time) (𝓝 p.A) := by
    rw [ht]
    exact Measure.row_lim d.o rfl
  have hclose : ∀ᶠ t in 𝓝[<] d.time, a.e.input t + (p.γ-a.e.S (a.e.U 0)) ≤ a.i.input t := by
    filter_upwards [Ioo_mem_nhdsLT a.rpos,hdr.eventually (eventually_lt_nhds hb)] with x hx hrow
    have hi := a.e.Umem hx
    have hL := hl.mono (Ioo_subset_Ioc_self hi) (right_mem_Ioc.mpr htop) hi.2.le
    have hR : p.γ ≤ a.i.input x := by
      change p.γ ≤ d.o.v.input x
      have ht' := d.o.v.X_interior ⟨hx.1,hx.2.trans_eq ht⟩
      have hy := Measure.high_row d.o (Ioo_subset_Ioc_self ht')
      have hu : Power.ζ p.A b c ((Measure.upper p).y (d.o.v.X x)) ≤ 0 :=
        le_of_not_gt (fun hh => hrow.not_gt (right_mem w hy hh).1)
      rw [Response.Traversal.input,(Measure.outer d.o w.H hq).input_eq ht']
      simp only [Measure.outer,Function.comp_apply,right_inv p w.H hy.le]
      rw [form w hz (w.H.1.trans hy) hy.ne']
      linarith only [mul_nonpos_of_nonneg_of_nonpos w.cfpos.le hu]
    rw [a.e.value _ hx]
    linarith only [hL,hR]
  have hh := a.e.toCurve.z_before a.i.toCurve a.rpos hs hgap hσL hσR hclose
  have horder (t : ℝ) (ht' : t ∈ Ioo 0 d.time) : a.e.z t < a.i.z t :=
    hl.all hs.le hh ht'
  have low : d.i.curve.low := by
    intro t ht'
    change a.e.input t ≤ _
    rw [a.e.value t ht']
    exact hl.quarter _ (Ioo_subset_Ioc_self (a.e.Umem ht'))
  have barrier := Response.Order.Varying.low.barrier d.i.curve low
  have cmp := Response.Order.Varying.Barrier.compare d.i.curve
    (d.o.curve.take ht.le) barrier (right_mem_Ioc.mpr a.rpos)
    (fun t hs' => (horder t hs').le)
  obtain ⟨t,h₁,h₂⟩ := exists_between a.rpos
  exact cmp.2 ⟨t,⟨h₁,h₂⟩,horder t ⟨h₁,h₂⟩⟩

include w hb hz in
/-- Every neutral in the joined range is a strict outward double maximum. -/
theorem curvature : One.Stable.Neutral p := by
  intro m r hcross hn
  obtain ⟨d⟩ := Saddle.ray_data p w.H hcross.zero hcross.pos hcross.ray.pos hcross.hit
  obtain ⟨k,hk,he⟩ := d.curvature hn
  rw [he]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr (response w hb hz d hn))

end ChamberInputs.Joined

namespace ChamberInputs
open FourCycles.One

/-- The conclusion at zero shift holds without any further gate on the
coefficients. A neutral orbit supplies the occupation and range tests. -/
theorem joined_neutral {p : Params} {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : b.d = 0) : One.Stable.Neutral p := by
  intro m r a hn
  have hA := h.A ▸ b.A_pos
  have hq := h.q ▸ b.q_pos
  have hq' := h.q ▸ b.q_lt
  have hk : 0 < p.k := sub_pos.mpr hq'
  have H := p.saddleRange_of_positive hA hq hq'
  have hm : 0 < index p := div_pos hk hq
  have hρ : b.ρ = b.A := sub_eq_zero.mp hd
  have hz : p.α = 0 := by
    have he := h.shift_eq
    rw [hd,mul_zero,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  obtain ⟨L,_,d,he⟩ := flights_of_return H a.upper a.visit.ret
  let s := d.paired H
  have heq : s.e.duration = s.i.duration := by
    rw [hn,←Real.exp_zero] at he
    exact sub_eq_zero.mp (Real.exp_injective he.symm)
  have hs : b.cutoff^2 < b.S := by
    by_contra! hh
    let z := Positive.Flights.of_saddle s
    exact heq.not_lt ((z.wings h).smooth_duration z.common (b.smooth_inc hh))
  have hcut : b.cutoff = 2*index p+1 := by
    unfold Positive.Profile.cutoff Positive.Profile.k index Params.k
    rw [h.q]
  have hS : 1 < b.S := by rw [hcut] at hs;nlinarith only [hm,hs]
  have hb : p.β = b.u*(b.S-1) := by
    have hu := h.correction_eq (-1)
    rw [hρ,h.A] at hu
    unfold Positive.correction at hu
    apply mul_left_cancel₀ (ne_of_gt (add_pos zero_lt_one hA))
    linear_combination -hu
  have hθ : p.θ < 0 := neg_pos.mp (h.u_eq ▸ b.u_pos)
  have hβ : 0 < p.β := hb.symm ▸ mul_pos b.u_pos (sub_pos.mpr hS)
  have hE : RegularEnd p := ⟨H,hq,hk,hz,hθ,hβ⟩
  have ht : ¬terminalTest p := fun E => heq.not_lt (hE.duration E s)
  unfold terminalTest at ht
  push Not at ht
  have hJ : Jbase b = b.S := by
    rw [Jbase,hρ,h.A,mul_div_cancel_right₀ _ (by positivity)]
    ring
  obtain ⟨b',c,w⟩ := Power.of_occupation h (hJ.symm ▸ hs) ht.1 ht.2.1
  have hh := ht.2.2
  rw [level_eq H hq hk,div_lt_div_iff₀ (by positivity) hβ,w.beta] at hh
  have hi : (p.A-index p)*(b'*c-1) < index p*(1+p.A)^2 := by
    apply lt_of_mul_lt_mul_left (a := -p.θ) _ (neg_pos.mpr hθ).le
    linarith only [hh]
  have hpos : 0 < (p.A-b')*(p.A-c) := by
    rw [w.roots] at hi
    have hless : (p.A-index p)*(b'+c+2) < (1+p.A)^2 := by
      apply lt_of_mul_lt_mul_left (a := index p) _ hm.le
      linarith only [hi]
    nlinarith only [hless,w.roots]
  have ha : p.A < b' := sub_neg.mp (neg_of_mul_pos_left hpos (sub_nonpos.mpr w.ac.le))
  exact Joined.curvature w ha hz m r a hn

end ChamberInputs
end
