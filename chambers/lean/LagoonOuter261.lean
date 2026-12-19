import LagoonEmber261

/-! The occupied outer well is charged to one chamber. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet}
def OuterBase (a:Sheet):=a.q∈Ioo 0 1 ∧ 0<a.u ∧ a.u<a.v ∧ a.v<a.w ∧ a.w<1
def OuterHeat (f:Coeff):=∃a:Sheet,a.OuterBase ∧ a.bears f
theorem Valid.outer_base (h:a.Valid) (hk:a.Outer):a.OuterBase:=⟨h.1,hk.1,h.sorted.1,h.sorted.2.1,hk.2⟩
theorem OuterBase.ember (h:a.OuterBase):a.Ember:=by
  obtain ⟨hq,hu,hv,hw,hh⟩:=h
  have he:a.Valid:=⟨hq,hv,hw,mul_pos (mul_pos (mul_pos hq.1 hu) (hu.trans hv)) (hu.trans (hv.trans hw)),
    mul_pos (mul_pos (mul_pos hq.1 (sub_pos.mpr (hv.trans (hw.trans hh)))) (sub_pos.mpr (hw.trans hh))) (sub_pos.mpr hh)⟩
  exact ⟨he,hu,he.outer_rises ⟨hu,hh⟩⟩
theorem weighted (hs:0≤s) (ht:0≤t) (he:s+t=1) {a b c d:ℝ} (ha:a<b) (hc:c<d):s*a+t*c<s*b+t*d:=by
  rcases hs.eq_or_lt with rfl|hs
  · simp only [zero_add] at he;simpa [he]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hs) (mul_le_mul_of_nonneg_left hc.le ht)
theorem outer_space:Convex ℝ {a:Sheet|a.OuterBase}:=by
  intro a ha b hb s t hs ht he
  change (s*a.q+t*b.q)∈Ioo 0 1 ∧ 0<s*a.u+t*b.u ∧ s*a.u+t*b.u<s*a.v+t*b.v ∧
    s*a.v+t*b.v<s*a.w+t*b.w ∧ s*a.w+t*b.w<1
  refine ⟨convex_Ioo 0 1 ha.1 hb.1 hs ht he,?_,weighted hs ht he ha.2.2.1 hb.2.2.1,
    weighted hs ht he ha.2.2.2.1 hb.2.2.2.1,?_⟩
  · simpa using weighted hs ht he ha.2.1 hb.2.1
  simpa [he] using weighted hs ht he ha.2.2.2.2 hb.2.2.2.2
theorem OuterHeat.join (h:OuterHeat f) (k:OuterHeat g):JoinedIn U f g:=by
  obtain ⟨a,ha,hf⟩:=h;obtain ⟨b,hb,hg⟩:=k
  exact (hf.travel outer_space.isPreconnected (fun x hx=>(show x.OuterBase from hx).ember.ashore) ha hb).join hg hb.ember.ashore
theorem Valid.source (h:a.Valid) (hu:0<a.u) (ht:0≤t) (hp:t^2<4*a.Δ)
    (hj:JoinedIn U f (a.F t)) (ho:(field f).cycles.encard=1):
    Node.Elliptic.Related f (a.F 0) ∧ Lagoon.Moored (a.F 0) ∧ a.Inner ∧ a.sign≤0:=by
  obtain ⟨he,hm⟩:=h.sail ht (fun s hs=>h.port hu ((pow_le_pow_left₀ hs.1 hs.2 2).trans_lt hp)) hj ho
  have hh:a.Inner:=by
    rcases h.order with hs|ho|hi
    · exact (hs.1.not_gt (hu.trans h.sorted.1)).elim
    · exact (h.no_outer ho hm.trap).elim
    exact hi
  exact ⟨he,hm,hh,le_of_not_gt fun hs=>(h.needs_split hs hm.trap).1.not_gt (hu.trans h.sorted.1)⟩
theorem Valid.sink (h:a.Valid) (hu:0<a.u) (ht:t≤0) (hp:t^2<4*a.Δ)
    (hj:JoinedIn U f (reverse (a.F t))) (ho:(field f).cycles.encard=1):
    a.bears f ∧ Lagoon.Moored a.ash:=by
  apply h.dock ht _ hj ho
  intro s hs
  have hh:=pow_le_pow_left₀ (neg_nonneg.mpr hs.2) (neg_le_neg hs.1) 2
  rw [neg_sq,neg_sq] at hh
  exact ⟨h.port hu (hh.trans_lt hp),h.shallow hu _⟩
theorem Valid.outer_heat (h:a.Valid) (hk:a.Outer) (ht:t≤0) (hp:t^2<4*a.Δ)
    (hj:JoinedIn U f (reverse (a.F t))) (ho:(field f).cycles.encard=1):OuterHeat f:=
  ⟨a,h.outer_base hk,(h.sink hk.1 ht hp hj ho).1⟩
end Sheet
end Chambers.Sct.Inlet
