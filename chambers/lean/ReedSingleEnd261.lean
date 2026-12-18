import ReedFinale261

/-! Exact single count in the three-direction
    one-saddle row with the given signs. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
theorem Label.enter (h:Label f v) (hg:Blocked f) (hd:Fixed v):Roof f v:=by
  obtain ⟨w,hw,_,_,hc⟩:=hg.ever h.1 h.2
  exact ⟨hg,hd,⟨w,hw.symm,hc⟩⟩
theorem Label.fixed (h:Label f v):∃ w,Label f w ∧ Fixed w:=by
  have hq:0<v.1.1:=h.1.well.mode.2.2.1
  have hq':v.1.1<1/3:=h.1.well.bound.1.2.1
  by_cases he:v.1.2=v.1.1/(1-2*v.1.1)^2
  swap;exact ⟨v,h,hq',he⟩
  let W(t:ℝ):Site:=((v.1.1,v.1.2+t),v.2)
  have hw:Tendsto W (𝓝[>] 0) (𝓝 v):=by
    have hc:Continuous W:=by unfold W;fun_prop
    simpa [W] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,h₁,h₂⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    (hw.eventually (h.1.near.and ((works hq).eventually (Duet.Hyper.near_join h.2.target_mem))))).exists
  refine ⟨W t,⟨h₁,h.2.trans h₂⟩,hq',?_⟩
  change v.1.2+t≠v.1.1/(1-2*v.1.1)^2
  rw [←he];exact (lt_add_of_pos_right _ ht).ne'

theorem access (k:Frame v a) (hp:deep (decode v)) (hc:Close f v) (ho:(field f).cycles.encard=1):
    Base.negativeAccess (reverse f):=by
  by_contra hn
  obtain ⟨w,hw,hi⟩:=(hc.and_eventually (first k.place hp).near).exists
  obtain ⟨u,hu,hf⟩:=(show Label f w from ⟨hi,hw⟩).fixed
  exact (hu.enter ⟨ho,hn⟩ hf).impossible
theorem reached:SideReached:=by
  rintro v a k hp _ ⟨f,hf,hc⟩
  exact ⟨f,hf,hc,access k hp hf hc⟩
end Chambers.Sct.Jump.Reed
namespace Chambers.Sct
theorem singles_reach:SinglesReach:=Jump.Reed.reached.singles
theorem singles_compare {x y:Row} (hx:x∈singles) (hy:y∈singles):
    ConnectedComponents.mk x=ConnectedComponents.mk y:=singles_reach.compare hx hy
theorem singles_count:(ConnectedComponents.mk '' singles).encard=1:=singles_reach.count
end Chambers.Sct