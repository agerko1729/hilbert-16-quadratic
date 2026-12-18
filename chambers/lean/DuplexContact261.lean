import DuplexMaximum261
import AscendStack261
import AscendTightMark261

/-! The only dangerous return radius near a strong obstruction
is the continuation of a unique double or triple contact. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (delta_eq)
variable {p : Params} {m n : Plane} {x y : ℝ}

abbrev σ (p : Params) (m : Plane) := FourCycles.Confinement.delta p.field m
def Touch (p : Params) (m : Plane) (x : ℝ) := Cross p m x ∧ deriv (σ p m) x=0

theorem Neutral.touch (u : Neutral p) : ∃ x,Touch p u.m x := by
  open FourCycles One.Stable Confinement in
  obtain ⟨y,_,hy,hr⟩ := launches u.back.1 u.holds
  let x := y true
  have hm := hr true
  have hh := disk_return u.back.1 u.holds u.zero (horiz p) hy hm x ⟨hy,le_rfl⟩
  have he := periodic_fixed u.back.1 u.holds u.zero (horiz p) hy hm
  obtain ⟨G,hG,hR⟩ := hh.orbit u.zero he
  have ha : launch u.m x∈G∩markRay u.m := hG.symm ▸ mem_singleton _
  rw [hR.periodic.eq_of_mem u.back.1 ha.1 hm] at hR
  exact ⟨x,⟨u.zero,u.high,hh,he⟩,by rw [σ,delta_eq hh u.zero,hR.deriv_eq u.back,u.slope,sub_self]⟩

theorem Touch.invalid (h : Touch p m x) : model p∉U := by
  obtain ⟨G,_,hr⟩ := h.1.ray.orbit h.1.zero h.1.fix
  intro he
  apply nonneutral he
  apply (Return.neutral_iff_return _).mpr
  rw [spec]
  exact ⟨_,_,_,hr,sub_eq_zero.mp ((delta_eq h.1.ray h.1.zero).symm.trans h.2)⟩

theorem Hub.above (h : Hub p) (hz : p.field.eval m=0) (hy : 0<m.2) : p.A≤m.2 :=
  (h.slope hy (Tests.data h.toBay.range hz hy).1).1.le

theorem Hub.only (h : Hub p) (hm : p.field.eval m=0) (hn : p.field.eval n=0)
    (hy : 0<m.2) (hz : 0<n.2) : m=n := by
  obtain ⟨_,he,hf,_,_⟩ := Ascend.zero_form h.toBay.ascend hm
  obtain ⟨_,he',hf',_,_⟩ := Ascend.zero_form h.toBay.ascend hn
  have hc := h.toBay.ascend.unique (h.above hm hy) hf
    (h.toBay.ascend.positive (h.slope hy hf).1 hf h.front.le).le (h.above hn hz) hf'
    (h.toBay.ascend.positive (h.slope hz hf').1 hf' h.front.le).le
  exact Prod.ext (by rw [he,he',hc]) hc

theorem Hub.alpha (h : Hub p) : p.α<0 := by
  unfold Params.α
  have := h.A
  have := h.front
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)
theorem Hub.short (h : Hub p) : Ascend.Short p := fun y hy =>
  h.enter y ⟨by linarith only [hy.1],hy.2.le⟩ hy.1.ne'

theorem Hub.no_two (h : Hub p) (a : Touch p m x) (b : Touch p m y) (hxy : x<y) : False := by
  have ha := h.toBay.ascend
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩ := Ascend.window b.1 (h.upper a.1.zero a.1.pos).2 a.1.ray.pos hxy.le
  have hg := FourCycles.enclosed_good a.1.surrounds a.1.zero
  apply Ascend.annulus ha.hp ha.left ha.right h.alpha ha.contrast hg a.1.pos
    (fun k hk => hret k ⟨hL.trans_le hk.1,hk.2⟩) hleft hright
  exact .inr (.inr (.inl ⟨x,y,hxy,⟨⟨⟨hl,hxy.trans hr⟩,sub_eq_zero.mpr a.1.fix⟩,a.2⟩,
    ⟨⟨⟨hl.trans hxy,hr⟩,sub_eq_zero.mpr b.1.fix⟩,b.2⟩⟩))
theorem Hub.unique_touch (h : Hub p) (a : Touch p m x) (b : Touch p m y) : x=y :=
  le_antisymm (le_of_not_gt (h.no_two b a)) (le_of_not_gt (h.no_two a b))

theorem Hub.cubic (h : Hub p) (a : Touch p m x) (hb : iteratedDeriv 2 (σ p m) x=0) :
    iteratedDeriv 3 (σ p m) x<0 := by
  have ha := h.toBay.ascend
  have hg := FourCycles.enclosed_good a.1.surrounds a.1.zero
  exact Ascend.cubic (L:=x-1) (R:=x+1) ha.hp ha.left ha.right h.alpha ha.contrast hg a.1.pos a.1.ray
    ⟨⟨⟨⟨by linarith,by linarith⟩,sub_eq_zero.mpr a.1.fix⟩,a.2⟩,hb⟩
end Chambers.Fence.Two