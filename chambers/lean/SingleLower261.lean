import SingleAverage261
import SingleDeck261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Arch
variable {g j x a t u : ℝ}
theorem Lift.small (h : Lift g j x a t) (ht : 0<t) (hl : 0≤u) (hr : u≤t) : Lift g j x a u := by
  obtain ⟨hp,hq⟩ := h.keep hl hr
  have hh := h.convex ht.le (s:=u/t) ⟨div_nonneg hl ht.le,(div_le_one ht).mpr hr⟩
  rw [div_mul_cancel₀ _ ht.ne'] at hh
  exact ⟨h.toFloor,h.high,hp,hq,hh⟩
theorem cross (j x a t : ℝ → ℝ)
    (hc : ∀s∈unitInterval,ContinuousAt j s ∧ ContinuousAt x s ∧ ContinuousAt a s ∧ ContinuousAt t s)
    (hs : ∀s∈unitInterval,Lift g (j s) (x s) (a s) (t s) ∧ 0<t s) :
    JoinedIn Twin.Pair.mixed (make g (j 0) (x 0) (a 0) (t 0)).boat (make g (j 1) (x 1) (a 1) (t 1)).boat := by
  apply Well.afloat (V:=fun s => make g (j s) (x s) (a s) (t s))
  · intro s ht
    obtain ⟨hj,hx,ha,hv⟩ := hc s ht
    have hz : ContinuousAt (fun s => scale (j s) (a s) (t s)) s := by unfold scale;fun_prop
    exact ⟨continuousAt_const.div hj (zero_lt_one.trans (hs s ht).1.pos).ne',ha,
      hx.mul hz,(continuousAt_const.sub hx).mul hz,continuousAt_const⟩
  exact fun s ht => (hs s ht).1.stream (hs s ht).2
theorem Lift.drift (h : Lift g j x a t) (hu : 0<u) (ht : u≤t) :
    JoinedIn Twin.Pair.mixed (make g j x a t).boat (make g j x a u).boat := by
  have hp := hu.trans_le ht
  have hx := cross (g:=g) (fun _ => j) (fun _ => x) (fun _ => a) (Binest.Simul.mix t u)
    (fun _ _ => ⟨continuousAt_const,continuousAt_const,continuousAt_const,(Binest.Simul.blending _ _).continuousAt⟩)
    (fun s hs => by
      have hh := Binest.Simul.above hp hu hs
      have hv : Binest.Simul.mix t u s≤t := by
        unfold Binest.Simul.mix
        linarith only [mul_nonneg hs.1 (sub_nonneg.mpr ht)]
      exact ⟨h.small hp hh.le hv,hh⟩)
  simpa only [Binest.Simul.start,Binest.Simul.finish] using hx
theorem Floor.lift (h : Floor g j x) (ha : 1<a) (hu : enough j x a) : Lift g j x a 0 :=
  ⟨h,ha,(h.bottom ha).1,(angle₀ ha).mpr hu,(h.bottom ha).2⟩

theorem Lift.near {α : Type*} [TopologicalSpace α] {z : α} {j x a t : α → ℝ}
    (hj : ContinuousAt j z) (hx : ContinuousAt x z) (ha : ContinuousAt a z) (ht : ContinuousAt t z)
    (h : Lift g (j z) (x z) (a z) (t z)) (hu : 0≤t z) :
    ∀ᶠ w in 𝓝 z,Lift g (j w) (x w) (a w) (t w) := by
  have hd := (zero_lt_one.trans h.pos).ne'
  have he := (sub_pos.mpr h.high).ne'
  have hf := (show 0<a z+t z-1 by linarith only [h.high,hu]).ne'
  have h₁ := (add_pos zero_lt_one (mul_pos h.l h.height)).ne'
  have h₂ := (add_pos zero_lt_one (mul_pos (h.l.trans h.toFloor.other) h.height)).ne'
  have hr : ContinuousAt (fun w => scale (j w) (a w) (t w)) z := by unfold scale;fun_prop
  have hw : ContinuousAt (fun w => sign (j w) (x w) (a w) (t w)) z := by unfold sign;fun_prop (disch := assumption)
  have hl : ContinuousAt (fun w => (j w-2)^2*(a w+t w)^2) z := by fun_prop
  have hk : ContinuousAt (fun w => mass (j w) (x w)*a w*(scale (j w) (a w) (t w))^2) z := by unfold mass;fun_prop
  have hm : ContinuousAt (fun w => (j w-2)*g) z := by fun_prop
  filter_upwards [hj.eventually_const_lt h.pos,hm.eventually_const_lt h.polar,hx.eventually_const_lt h.l,
    hx.eventually_lt_const h.r,ha.eventually_const_lt h.high,hr.eventually_const_lt h.height,
    hl.eventually_lt hk h.gap,hw.eventually_const_lt h.merit] with w ha hb hc hd he hf hg hh
  exact ⟨⟨h.unit,ha,hb,hc,hd⟩,he,hf,hg,hh⟩
end Chambers.Flank.Arch