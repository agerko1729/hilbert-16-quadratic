import KeelGuard261

/-! At nonexceptional homogeneous data the
    upper strong nest has at most one neutral
    radius, also during a lower collision or loop. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open Restoration Ascend.Motion
open ChamberSourceVariation (ray)
namespace Strong
variable (h:Peak v a) (ha:0<(decode v).α)
include h ha
theorem isolated (hx:Hit a v x):∀ᶠ t in 𝓝[≠] x,D a (t,v)≠0:=
  Ascend.isolated (h.good hx) (h.tr_neg ha).ne hx.ray.pos
    (disk_return hx.periodic hx.surrounds hx.zero (horiz _) hx.ray.pos hx.launch_mem)
theorem left (hx:Inner a v x):∀ᶠ t in 𝓝[<] x,D a (t,v)<0:=by
  filter_upwards [(isolated h ha hx.1.1).filter_mono (nhdsLT_le_nhdsNE _),Ioo_mem_nhdsLT hx.1.1.ray.pos] with t ht hy
  exact (hx.2 _ hy.1 hy.2).lt_of_ne ht
theorem bound (k : Fixed v) (u : Unit a v x) (hL : 0<y) (hz : Hit a v z) (hle : y≤z) :
    ∃ L R,L<y ∧ z<R ∧ ¬ FourCountingMultiplicity (scalar a v) L R:=by
  have hp:=(h.need ha k u).1
  obtain ⟨L,R,h₁,hl,hr,hleft,hright,hret⟩:=Ascend.sink_window hz (h.tr_neg ha) hL hle
  have ht : ∀ x∈Icc L R,HasRay (decode v).field (a v) x:=fun x hx=>hret x ⟨h₁.trans_le hx.1,hx.2⟩
  exact ⟨L,R,hl,hr,Ascend.sink_bound (.inl hp) ⟨h.good hz,(h.tr_neg ha)⟩ h.height ht hleft hright
    (fun _ u=>Ascend.sink_cubic hp k.2 ⟨h.good hz,(h.tr_neg ha)⟩ h.height (ht _ (Ioo_subset_Icc_self u.1.1.1)) u)⟩
theorem guarded (k : Fixed v) (u : Unit a v x) (hf : Hit a v y) (hne : x≠y) :
    iteratedDeriv 2 (scalar a v) x≠0 ∧ dr a (y,v)≠0:=by
  have hb : Hit a v (max x y):=by rcases max_choice x y with he|he <;>rw [he];exact u.1;exact hf
  obtain ⟨l,r,hl,hr,ht⟩:=bound h ha k u (lt_min u.1.ray.pos hf.ray.pos) hb min_le_max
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
  exact (guarded h ha k u w.1 hn).2 w.2

theorem response (hp : (decode v).admissible) (u : Unit a v x) : 0<col (D a) B (x,v) ∧
    (iteratedDeriv 2 (Confinement.delta (decode v).field (a v)) x=0 →
    Q (D a) (x,v) rad (Jump.Y v)<score a v x*Q (D a) (x,v) rad B) :=by
  have hu:=h.at_hit u.1
  have hs : Ascend.SinkMode (decode v):=.inl hp
  have h₀ : (a ∘ g v) 0=a v:=by simp
  obtain ⟨hm,ht⟩:=hs.derivatives h.branch_reg (by rw [h₀];exact h.height)
    (by rw [h₀];exact ⟨h.good u.1,(h.tr_neg ha)⟩) (by rw [h₀];exact u.1.ray) (h.ray_neutral u).1 (h.ray_neutral u).2
  rw [←view_eq,(cols hu.differentiableAt).2] at hm
  refine ⟨hm,fun hz=>?_⟩
  rw [←view_eq,slice_eq] at ht
  have hd:=ht hz
  have hc : ContinuousAt (fun s:ℝ=>(s,v)) x:=by fun_prop
  have he : ratio (D a ∘ Jump.view v) =ᶠ[𝓝 x] score a v:=by
    filter_upwards [hc.eventually hu.eventually_analyticAt] with s hh
    exact ratio_eq hh.differentiableAt
  have hr (b : Node) : HasDerivAt (fun s=>col (D a) b (s,v)) (Q (D a) (x,v) rad b) x:=
    col_D hu ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v)) rfl
  rw [he.deriv_eq] at hd
  unfold score at hd ⊢
  rw [((hr (Jump.Y v)).fun_div (hr B) hm.ne').deriv] at hd
  rw [div_mul_eq_mul_div,lt_div_iff₀ hm]
  rw [div_lt_iff₀ (sq_pos_of_pos hm),zero_mul,sub_neg] at hd
  exact hd


end Strong
end Chambers.Sct.Jump.Shoal.Keel