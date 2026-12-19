import LagunaSecure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Sec)
variable {a b:Sheet}{c:Sec}
structure Magma (a:Sheet) (c:Sec) (f:Coeff):Prop where
  coal:a.Coal f
  fiber:c.Fiber a.helm
  low:c.α^2≤a.helm.α^2
  time:a.helm.d≤c.d
theorem Magma.extend (h:a.Magma c f):∃b:Sheet,b.Magma c f ∧ a.helm.α^2<b.helm.α^2:=by
  let e:=a.helm
  have hp:0<e.P:=h.coal.1.good.leading
  have hl:e.Live:=h.coal.1.live
  obtain ⟨H,ht,hm⟩:=h.coal.1.match_helm
  have hb:Tendsto e.bend (𝓝 0) (𝓝 e):=by simpa only [hl.bend0 hp.ne'] using (hl.bend_cont hp.ne').tendsto
  have h₁:∀ᶠ t in 𝓝[<] (0:ℝ),let b:=H (e.bend t); b.Magma c f ∧ a.helm.α^2<b.helm.α^2:=by
    filter_upwards [self_mem_nhdsWithin,(hb.eventually hm).filter_mono nhdsWithin_le_nhds,
      (hl.partner hp.ne').filter_mono nhdsWithin_le_nhds,
      ((ht.comp hb).eventually h.coal.near).filter_mono nhdsWithin_le_nhds,
      Lagoon.less_left (hl.du hp.ne') zero_lt_one] with t hs hh hd hf' he'
    let b:=H (e.bend t)
    have hi:b.Side:=hh.1
    have hj:b.helm=e.bend t:=hh.2
    have hy:b.helm.model=e.arc t:=by rw [hj,hd.2.2]
    have hz:b.helm.α=e.Z t:=by
      rw [hj,Sec.α,show (e.bend t).ω=(1-(e.bend t).r)/e.Z t from rfl]
      have hw:=sub_ne_zero.mpr hd.1.2.1.symm
      by_cases hk:e.Z t=0
      · simp [hk]
      field_simp
    have hu:a.helm.α^2<b.helm.α^2:=by rw [hz];exact hl.fatter hp hs
    have hx:b.helm.d<a.helm.d:=(congrArg Base.d hy).trans_lt (he'.trans_eq e.u0)

    exact ⟨⟨hf',h.fiber.trans (hj.symm ▸ hd.2.1),h.low.trans hu.le,hx.le.trans h.time⟩,hu⟩
  obtain ⟨t,hh⟩:=h₁.exists;exact ⟨_,hh⟩
def Pool (a:Sheet) (f:Coeff):=∃ᶠ b in 𝓝 a,b.Coal f
theorem pool_closed (f:Coeff):IsClosed {a:Sheet | a.Pool f}:=by
  have he:{a:Sheet | a.Pool f}=closure {a|a.Coal f}:=by ext;exact mem_closure_iff_frequently.symm
  rw [he];exact isClosed_closure
theorem Coal.collision (h:a.Coal f) (ho:(field f).cycles.encard=1):
    ∃b:Sheet,b.Plateau ∧ b.u=b.v ∧ b.Pool f:=by
  let c:=a.helm
  let T:=closure {b:Sheet | b.Magma c f}
  have hh:T⊆panelSea c:=by
    apply closure_minimal _ (compact_panelSea c).isClosed
    intro b hk
    exact hk.coal.1.fit (hk.coal.1.anchor hk.coal.2.2.trap) hk.fiber.1.symm h.1.z hk.low hk.time
  have hk:IsCompact T:=(compact_panelSea c).of_isClosed_subset isClosed_closure hh
  have hr:a.Magma c f:=⟨h,c.self,le_rfl,le_rfl⟩
  have hp:∀b∈T,b.Plateau:=fun _ hy=>plateau_of h.1 (hh hy)
  obtain ⟨b,hb,hm⟩:=hk.exists_isMaxOn ⟨a,subset_closure hr⟩
    (show ContinuousOn (fun b:Sheet=>b.helm.α^2) T from fun _ hy=>((hp _ hy).cα.pow 2).continuousWithinAt)
  have hh:=hp _ hb
  have hu:∃ᶠ y in 𝓝 b,y.Magma c f:=mem_closure_iff_frequently.mp hb
  have hg:=hh.fiber (hu.mono fun _ h=>h.fiber)
  rcases hh.2.1.eq_or_lt with he|he
  · exact ⟨b,hh,he,hu.mono fun _ h=>h.coal⟩
  have hz:b.Side:=⟨(show b.Stair from ⟨he,hh.2.2⟩).valid hh.1,hh.2.2⟩
  have hi:=hz.held hg (hu.mono fun _ he=>⟨he.coal,he.fiber,hm (subset_closure he)⟩) ho
  have hd:b.helm.d≤c.d:=by
    by_contra! he
    obtain ⟨_,hx,hy⟩:=(hu.and_eventually (hh.cd.eventually_const_lt he)).exists
    exact hy.not_ge hx.time
  have hB:b.Magma c f:=⟨hi,hg,hm (subset_closure hr),hd⟩
  obtain ⟨x,hx,hy⟩:=hB.extend;exact (hy.not_ge (hm (subset_closure hx))).elim
end Sheet
end Chambers.Sct.Inlet
