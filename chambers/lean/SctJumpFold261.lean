import SctJumpSide261

/-! At nonexceptional leading data a neutral and a
    different return exhaust the strong nest. The
    former is a strict fold and the latter simple. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Restoration Confinement
variable {a : Site→Plane} {v : Site} {x y z : ℝ}
abbrev scalar (a : Site→Plane) (v : Site) := Confinement.delta (decode v).field (a v)
def Fixed (v : Site) := v.1.1<1/3 ∧ (decode v).nonexceptional
theorem Fixed.near (h : Fixed v) : ∀ᶠ w in 𝓝 v,Fixed w:=by
  have he : 1-2*v.1.1≠0:=by linarith only [h.1]
  have hb : ContinuousAt (fun u:Site=>u.1.2-u.1.1/(1-2*u.1.1)^2) v:=by fun_prop (disch:=positivity)
  filter_upwards [continuousAt_fst.fst.eventually_lt_const h.1,hb.eventually_ne (sub_ne_zero.mpr h.2)]
    with w h h'
  exact ⟨h,sub_ne_zero.mp h'⟩

namespace Frame
variable (h : Frame v a)
include h
theorem need (k : Fixed v) (u : Unit a v x) : (decode v).admissible:=
  (Menace.demand h.range k.1 h.pos h.sink (h.tangent u)).1
theorem bound (k : Fixed v) (u : Unit a v x) (hL : 0<y) (hz : Hit a v z) (hle : y≤z) :
    ∃ L R,L<y ∧ z<R ∧ ¬ FourCountingMultiplicity (scalar a v) L R:=by
  have hp:=h.need k u
  obtain ⟨L,R,h₁,hl,hr,hleft,hright,hret⟩:=Ascend.sink_window hz h.tr_neg hL hle
  have ht : ∀ x∈Icc L R,HasRay (decode v).field (a v) x:=fun x hx=>hret x ⟨h₁.trans_le hx.1,hx.2⟩
  exact ⟨L,R,hl,hr,Ascend.sink_bound (.inl hp) ⟨h.good hz,h.tr_neg⟩ h.pos ht hleft hright
    (fun _ u=>Ascend.sink_cubic hp k.2 ⟨h.good hz,h.tr_neg⟩ h.pos (ht _ (Ioo_subset_Icc_self u.1.1.1)) u)⟩
theorem guarded (k : Fixed v) (u : Unit a v x) (hf : Hit a v y) (hne : x≠y) :
    iteratedDeriv 2 (scalar a v) x≠0 ∧ dr a (y,v)≠0:=by
  have hb : Hit a v (max x y):=by rcases max_choice x y with he|he <;>rw [he];exact u.1;exact hf
  obtain ⟨l,r,hl,hr,ht⟩:=h.bound k u (lt_min u.1.ray.pos hf.ray.pos) hb min_le_max
  have hx : Neutral (scalar a v) l r x:=⟨⟨⟨hl.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hr⟩,
    sub_eq_zero.mpr u.1.fix⟩,(dr_eq (h.at_hit u.1).differentiableAt).symm.trans u.2⟩
  have hy : ZeroAt (scalar a v) l r y:=⟨⟨hl.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hr⟩,sub_eq_zero.mpr hf.fix⟩
  refine ⟨fun he=>ht (.inr (.inr (.inr (.inl ⟨x,y,hne,⟨hx,he⟩,hy⟩)))),fun hd=>?_⟩
  have hz : Neutral (scalar a v) l r y:=⟨hy,(dr_eq (h.at_hit hf).differentiableAt).symm.trans hd⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact ht (.inr (.inr (.inl ⟨x,y,h,hx,hz⟩)))
  exact ht (.inr (.inr (.inl ⟨y,x,h,hz,hx⟩)))
theorem unit_unique (k : Fixed v) (u : Unit a v x) (w : Unit a v y) : x=y:=by
  by_contra hn
  exact (h.guarded k u w.1 hn).2 w.2
theorem no_more (k : Fixed v) (u : Unit a v x) (w : Hit a v y) (t : Hit a v z) (hy : y<z) : x=y ∨ x=z:=by
  have hp:=h.need k u
  have hd:=(dr_eq (h.at_hit u.1).differentiableAt).symm.trans u.2
  rcases lt_trichotomy x y with h₁|h₁|h₁
  · let s : Ascend.Stack (decode v) (a v):=⟨x,y,z,h₁,hy,u.1,w,t,h.tr_neg.ne⟩
    exact ((s.medium_slopes h.range hp k.2).1.ne' hd).elim
  · exact .inl h₁
  rcases lt_trichotomy x z with h₂|h₂|h₂
  · let s : Ascend.Stack (decode v) (a v):=⟨y,x,z,h₁,h₂,w,u.1,t,h.tr_neg.ne⟩
    exact ((s.medium_slopes h.range hp k.2).2.1.ne hd).elim
  · exact .inr h₂
  let s : Ascend.Stack (decode v) (a v):=⟨y,z,x,hy,h₂,w,t,u.1,h.tr_neg.ne⟩
  exact ((s.medium_slopes h.range hp k.2).2.2.ne' hd).elim
end Frame
end Chambers.Sct.Jump
