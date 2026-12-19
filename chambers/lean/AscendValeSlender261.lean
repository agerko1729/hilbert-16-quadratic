import AscendValePoints261
import TridentTight261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

open Peak (tail)
variable {f : Coeff} {b : Bool} {R : ℝ}

theorem far (h : Stack p m) (ht : p.field.trace m<0) (hu : model p∈U) (hc : h.c<R) (hr : 0≤δ p m R) :
    h.r≤R := by
  by_contra! hn
  have hf := FourCycles.Confinement.disk_return h.high.periodic h.high.surrounds h.high.zero
    (FourCycles.Confinement.horiz p) h.high.ray.pos h.high.launch_mem
  exact hn.not_ge (top_le h hu ht hc (fun x hx=>hf x ⟨h.mid.ray.pos.trans_le hx.1,hx.2.trans hn.le⟩) hr)

theorem Harbor.thin (u : Harbor f b p) (h : Mark p) (hs : Septic p) :
    Tendsto (fun n=>(u.nests n).r) tail (𝓝 0) := by
  have ht := u.paths
  rw [u.shrinks h hs.1] at ht
  have ha := u.toFleet.toParcel.tail_lands
  rw [u.here,u.atV] at ha
  obtain ⟨P,hP⟩ := order_exists h hs
  apply tendsto_order.mpr
  refine ⟨fun r hr => Eventually.of_forall (fun n=>hr.trans (u.nests n).high.ray.pos),?_⟩
  intro r hr
  obtain ⟨v,hv,hh⟩ := Hopf.stable_test P (point_trace h) (mul_pos hP (show (0:ℝ)<1 by norm_num)) hr
  filter_upwards [ht.eventually (Iio_mem_nhds hv.1),ha.eventually hh] with n hn he
  have hz : vel (model (u.v n)) (u.a n)=0 := (evalu ..).symm.trans (u.nests n).low.zero
  have hi : 0<δ (u.v n) (u.a n) v := by simpa [Hopf.displacement,Parcel.arrival,model_field,δ] using he hz
  exact (far (u.nests n) (u.sink n) (u.members n) hn hi.le).trans_lt hv.2

theorem Harbor.petite (u : Harbor f b p) (h : Mark p) (hs : Septic p) (hR : 0<R) :
    ∀ᶠ n in tail,3≤(Hopf.small (model (u.v n)) (u.a n) R).encard := by
  have ht : u.chart.field.trace u.src=0 := by rw [u.here,u.atV];exact h.weak
  have hc := u.paths
  rw [u.shrinks h hs.1] at hc
  have hr := u.thin h hs
  have hl := squeeze_zero (fun n => (u.nests n).low.ray.pos.le) (fun n => (u.nests n).lc.le) hc
  have h₁ := Parcel.contracts ht hR hl (fun n => (u.nests n).low)
  have h₂ := Parcel.contracts ht hR hc (fun n => (u.nests n).mid)
  have h₃ := Parcel.contracts ht hR hr (fun n => (u.nests n).high)
  filter_upwards [h₁,h₂,h₃] with n ha hb hc
  let z:=u.nests n
  let X := Set.range z.low.L.z
  let Y := Set.range z.mid.L.z
  let Z := Set.range z.high.L.z
  have hxy : X≠Y := Last.separated _ _ z.lc.ne
  have hyz : Y≠Z := Last.separated _ _ z.cr.ne
  have hxz : X≠Z := Last.separated _ _ (z.lc.trans z.cr).ne
  have hb' : ({X,Y,Z} : Set FourCycles.Orbit).encard=3 := by
    rw [encard_insert_of_notMem (by simp [hxy,hxz]),encard_pair hyz]
    norm_num
  have hs : {X,Y,Z}⊆Hopf.small (model (u.v n)) (u.a n) R := by
    exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  exact hb' ▸ encard_mono hs

end Chambers.Ascend.Basin.Vale
