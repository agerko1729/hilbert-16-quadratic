import SpringFleet261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
namespace Fleet
variable (w:Fleet f p m) {K:Set Space}
def flow (i:ℕ):=(w.v i).make
def point (i:ℕ):=launch (w.n i) (w.x i)
def Guarded:=∃K:Set Space,IsClosed K ∧ Limit.AffineLocal.Expands (-p.make) K ∧ ∀ᶠ i in (tail:Filter ℕ),Lift.up '' w.g i⊆K
theorem ends (h:Corners.Room p.make m) (ha:Family p M N) (hs:w.Guarded):∃z,Tendsto w.point tail (𝓝 z) ∧
    ((z=m ∧ tr p.make m=0) ∨ ∃G,(field p.make).PeriodicOrbit G ∧ z∈G):=by
  obtain ⟨K,hK,hp,hg⟩:=hs
  have hn:=Node.neg_infinity h.inf
  have he:∀ᶠ i in (tail:Filter ℕ),Limit.AffineLocal.Stays (-w.flow i) K (w.point i):=
    hg.mono fun i hi=>(w.red i).stay (w.haul i).1 hi
  obtain ⟨z,hz,hw⟩:=Limit.AffineLocal.held hK w.fields.neg
    (Limit.Inlet.localized (Wheel.simple_rev h.simple) hn)
    (by rw [neg_neg];exact Limit.Inlet.localized h.simple h.inf) hn hp he
  refine ⟨z,hz,?_⟩
  rcases hw with ⟨he,ht⟩|⟨G,hG,hz⟩
  · rw [Node.neg_vel,neg_eq_zero] at he
    rw [Node.neg_tr,neg_eq_zero] at ht
    have hh:z.2=m.2:=tendsto_nhds_unique hz.snd_nhds (by simpa [point,launch] using w.marks.snd_nhds)
    have hv:z=m:=Prod.ext (by rw [(ha.root he).2.1,(ha.root h.zero).2.1,hh]) hh
    exact .inl ⟨hv,hv ▸ ht⟩
  exact .inr ⟨G,Sct.Inlet.neg_periodic hG,hz⟩
open Surge (measured speed)
theorem fork (h:Corners.Room p.make m) (hb:Family p M N) (hc:w.Guarded): (Tendsto w.point tail (𝓝 m) ∧ tr p.make m=0) ∨
    ∃x G,Tendsto w.x tail (𝓝 x) ∧ Red p m x G:=by
  obtain ⟨z,hz,⟨he,ht⟩|⟨G,hG,ha⟩⟩:=w.ends h hb hc
  · exact .inl ⟨he ▸ hz,ht⟩
  right
  let x:=z.1-m.1
  have hn:Tendsto w.x tail (𝓝 x):=by
    have ht:=hz.fst_nhds.sub w.marks.fst_nhds
    simpa [point,launch,x] using ht
  have hh:z=launch m x:=by
    apply Prod.ext
    · simp [x,launch]
    simp only [launch,Prod.snd_add,add_zero]
    exact tendsto_nhds_unique hz.snd_nhds (by simpa [point,launch] using w.marks.snd_nhds)
  rw [hh] at ha
  have hs:=h.surround hG
  have hx:0<x:=by
    apply lt_of_le_of_ne (ge_of_tendsto hn (.of_forall (fun i=>(w.red i).hit.1.pos.le)))
    intro he
    rw [←he,launch,show ((0,0):Plane)=0 from rfl,add_zero] at ha
    exact hs.1 ha
  have he: (field p.make).eval m=0:=(field_eval ..).trans h.zero
  have hv: (field p.make).T (1,0)=0:=horizontal p
  have hl:=disk_return hG hs he hv hx ha _ ⟨hx,le_rfl⟩
  have hd:=periodic_fixed hG hs he hv hx ha
  refine ⟨x,G,hn,⟨hl,sub_eq_zero.mpr hd⟩,?_,hG,ha⟩
  rw [←speed he hl]
  apply ge_of_tendsto ((measured he hl).tendsto.comp ((w.fields.prodMk_nhds w.marks).prodMk_nhds hn))
  filter_upwards [] with i
  simp only [comp_apply,flow,speed ((w.haul i).1.view.2.2).1 (w.red i).hit.1]
  exact (w.red i).up

end Fleet
end Chambers.Rock.Spring