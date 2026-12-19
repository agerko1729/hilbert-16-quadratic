import QuayOpens261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)
open Rock.Beacon (pack input forceGap)
open ChamberResponse (yA)
open Sct.Jump.Wire (vector)

structure Both (v:Site) (a:Site→Plane) (x:ℝ) where
  c:Knot v
  G:Orbit
  panel:Panel v c
  data:ChamberLoopGeometry.Data G c
  member:launch (a v) x∈G
  hit:ReturnAt (decode v).field G (rayReturn (decode v).field (a v)) x
  contact:ChamberNegativeAction.Contact data
theorem both (k:Peak v a) (ha:0<(decode v).α) (hu:Critical a v x) (hn:circuit (F v)):
    Nonempty (Both v a x):=by
  have h:=k.sound
  obtain ⟨s,hs⟩:=Crest.tip h.toArea (h.toArea.negative_C h.dn)
  obtain ⟨z⟩:=Jetty.bridge h (k.sunny hn) hs hn
  obtain ⟨G,hG,hr⟩:=hu.1.ray.orbit k.eval hu.1.fix
  have hx:launch (a v) x∈G∩markRay (a v):=hG.symm ▸ mem_singleton _
  have hh:G⊆upperHalfPlane:=by rw [hr.periodic.eq_of_mem hu.1.periodic hx.1 hu.1.launch_mem];exact hu.1.upper
  obtain ⟨c,b,hk,_,he⟩:=ChamberNegativeAction.path h.pos (by linarith only [h.low]) h.dn h.theta.le ha
    z hr (k.convert.mp hu).one hh
  obtain ⟨P⟩:=Jetty.gauge h.toArea hs hk he.2.1
  exact ⟨⟨c,G,P,b,hx.1,hr,he⟩⟩
theorem Both.splits (b:Both v a x):0<fderiv ℝ b.panel.gap v B.2:=by
  change 0<fderiv ℝ b.panel.gap v (vector ChamberTimeIntegral.jDir)
  rw [b.panel.measure]
  exact div_pos b.contact.2.2.1.2.2.1 (ChamberLoopGeometry.bottom b.c)

def Works (a:Site→Plane) (v:Site) (x:ℝ) (d:Site):=col (D a) (0,d) (x,v)<0 ∧ Clears v d
theorem Works.opens (hd:Works a v x d) (k:Peak v a) (ha:0<(decode v).α) (h:Inner a v x)
    (hf:(field f).cycles.encard=1) (hs:Settle f v):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Label f (line d (v,t)):=opening k ha h hf hs hd.2 hd.1

theorem rise (k:Peak v a) (ha:0<(decode v).α) (hu:Critical a v x):
    ∃ d:Site,d.1=0 ∧ 0<d.2.1 ∧ Works a v x d:=by
  by_cases hn:circuit (F v)
  · obtain ⟨b⟩:=both k ha hu hn
    obtain ⟨X,hX,ho,hi⟩:=b.contact.2.2.2
    obtain ⟨K,hK,hV⟩:=Rock.Beacon.reading_Y b.data k.index k.pin hu.1 b.member b.hit (k.convert.mp hu).one
    have he:0<ChamberTimeIntegral.orbit b.data X:=(div_pos_iff_of_pos_right b.data.d.bottom).mp hi
    rw [hV] at he
    refine ⟨-vector X,neg_zero,neg_pos.mpr hX,?_,.inr ⟨_,b.panel,b.splits,?_⟩⟩
    · change input (decode v) a x (-vector X)<0
      rw [map_neg];exact neg_neg_of_pos (pos_of_mul_pos_right he hK.le)
    rw [map_neg,b.panel.measure];exact neg_pos.mpr ho
  let C:Site→L[ℝ]ℝ:=input (decode v) a x
  have hb:0<C B.2:=(Strong.response k ha hu).1
  let j:Site:=(0,1,0,0)
  let t:=(-1-C j)/C B.2
  refine ⟨j+t • B.2,by simp [j,B],by simp [j,B],?_,.inl hn⟩
  change C (j+t • B.2)<0
  rw [map_add,map_smul,smul_eq_mul]
  unfold t;rw [div_mul_cancel₀ _ hb.ne'];linarith
end Chambers.Quay
