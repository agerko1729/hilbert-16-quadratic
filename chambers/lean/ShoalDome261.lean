import ShoalLabel261
/-! At a clean order-two boundary point all
    approaching two-orbit chambers coincide.
    This chamber label persists on the sheet. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
variable (k:Peak v a) (hq:Quint v) {H:Signed (decode v).field (a v)} (s:Solve H)
theorem approach {w:Key} (hr:0≤rod w) (hb:bias w≤0) (hg:0≤gain w):∃ᶠ y in 𝓝 w,y∈Quarter:=by
  let P(t:ℝ):Key:=(w.1,(rod w+t,bias w-t),gain w+t)
  have hc:Continuous P:=by unfold P;fun_prop
  have he:P 0=w:=by simp [P,rod,bias,gain]
  have ht:Tendsto P (𝓝[>] 0) (𝓝 w):=by rw [←he];exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  apply ht.frequently
  have hh:∀ᶠ t in 𝓝[>] (0:ℝ),P t∈Quarter:=by
    filter_upwards [eventually_mem_nhdsWithin] with t h
    exact ⟨add_pos_of_nonneg_of_pos hr h,sub_neg.mpr (hb.trans_lt h),add_pos_of_nonneg_of_pos hg h⟩
  exact hh.frequently
theorem from_floor (z:Space):∃ᶠ y in 𝓝 (floor z),y∈Quarter:=approach le_rfl le_rfl le_rfl

structure Dome (s:Solve H) where
  r:ℝ
  pos:0<r
  smooth:∀ w∈Metric.ball (locus v) r,ContinuousAt s.map w ∧ ContinuousAt (F ∘ s.map) w
  regular:∀ w∈Metric.ball (locus v) r,w∈Quarter → Strong (s.map w) ∧ F (s.map w)∈U
include k hq in
theorem dome (hc:Clean v):Nonempty (Dome s):=by
  have hm:=s.upto k hq
  have ht:∀ᶠ w in 𝓝 (locus v),(ContinuousAt s.map w ∧ ContinuousAt (F ∘ s.map) w) ∧
      (w∈Quarter → Strong (s.map w) ∧ F (s.map w)∈U):=by
    filter_upwards [s.regular k hq,hm.eventually hc.near,hm.eventually (range_near k.well.mode),
      (s.map_reg k).eventually (by simp)] with w ht ha hw hs
    refine ⟨⟨hs.continuousAt,(works hw.2.2.1).comp hs.continuousAt⟩,fun h=>?_⟩
    obtain ⟨hh,hu⟩:=ht h ha.1
    exact ⟨hh,hu (ha.2 hh.2.1)⟩
  obtain ⟨r,hr,h⟩:=Metric.mem_nhds_iff.mp ht
  exact ⟨⟨r,hr,fun _ hw=>(h hw).1,fun _ hw=>(h hw).2⟩⟩

namespace Dome
variable {s} (d:Dome s) {t w:Key}
def ball:=Metric.ball (locus v) d.r
def sector:=d.ball ∩ Quarter
theorem home:d.ball∈𝓝 (locus v):=Metric.ball_mem_nhds _ d.pos
theorem nonempty:d.sector.Nonempty:=by
  obtain ⟨w,hw,hh⟩:=((from_floor (axis v)).and_eventually d.home).exists
  exact ⟨w,hh,hw⟩
theorem join (ht:t∈d.sector) (hw:w∈d.sector):JoinedIn U (F (s.map t)) (F (s.map w)):=by
  have hc:IsPathConnected d.sector:=((convex_ball _ _).inter Patch.convex).isPathConnected d.nonempty
  have hs:ContinuousOn (F ∘ s.map) d.sector:=fun _ h=>(d.smooth _ h.1).2.continuousWithinAt
  have hh:(F ∘ s.map) '' d.sector ⊆ U:=by rintro _ ⟨y,hy,rfl⟩;exact (d.regular y hy.1 hy.2).2
  exact ((hc.image' hs).joinedIn _ (mem_image_of_mem _ ht) _ (mem_image_of_mem _ hw)).mono hh
include k hq
theorem marked (h:Label f v) (hw:w∈d.sector):Marked f (s.map w):=by
  obtain ⟨t,⟨ht,_,hm⟩,hb⟩:=((s.label k hq h).and_eventually d.home).exists
  have hg:=((d.smooth _ hb).2.eventually (Duet.Hyper.near_join hm.2.target_mem))
  obtain ⟨y,hy,he,hb⟩:=((approach ht.1.le ht.2.1.le ht.2.2.ge).and_eventually
    (hg.and (Metric.isOpen_ball.mem_nhds hb))).exists
  exact ⟨(d.regular w hw.1 hw.2).1,hm.2.trans (he.trans (d.join ⟨hb,hy⟩ hw))⟩
include d in
theorem nearby (h:Label f v):∀ᶠ z in 𝓝 (axis v),Label f (tower z):=by
  have ht:ContinuousAt floor (axis v):=by unfold floor;fun_prop
  filter_upwards [ht.eventually d.home,s.sheet_eq k hq] with z hz he
  have hh:= (d.smooth _ hz).1.tendsto
  rw [he] at hh
  refine ⟨h.1,mem_closure_iff_frequently.mpr (hh.frequently ?_)⟩
  exact ((from_floor z).and_eventually (Metric.isOpen_ball.mem_nhds hz)).mono (fun y hy=>d.marked k hq h ⟨hy.2,hy.1⟩)
end Dome
end Patch

theorem Label.dome (h:Clean v):∃ a:Site→Plane,∃ _:Peak v a,∃ H:Signed (decode v).field (a v),∃ s:Patch.Solve H,Nonempty (Patch.Dome s):=by
  obtain ⟨a,k⟩:=h.1.peak
  obtain ⟨H⟩:=(Patch.hasTrace k h.1.quint).sectionFlow
  obtain ⟨s⟩:=Patch.solve k h.1.quint H
  exact ⟨a,k,H,s,Patch.dome k h.1.quint s h⟩
theorem Label.unique {g:Coeff} (h:Clean v) (hf:Label f v) (hg:Label g v):JoinedIn U f g:=by
  obtain ⟨a,k,H,s,⟨d⟩⟩:=Label.dome h
  obtain ⟨z,hz⟩:=d.nonempty
  exact (d.marked k h.1.quint hf hz).2.trans (d.marked k h.1.quint hg hz).2.symm
theorem Label.near (h:Clean (tower z)) (hf:Label f (tower z)):∀ᶠ w in 𝓝 z,Label f (tower w):=by
  obtain ⟨a,k,H,s,⟨d⟩⟩:=Label.dome h
  exact d.nearby k h.1.quint hf

end Chambers.Sct.Jump.Shoal
