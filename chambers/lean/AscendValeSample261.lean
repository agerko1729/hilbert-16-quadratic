import AscendValeLift261
import AscendValeSlender261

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

variable {f : Coeff} {b : Bool}

theorem Harbor.sample (u : Harbor f b p) (h : Mark p) (hs : Septic p)
    (ha : Pin p (vertex p) a) (B : Half H) : (code p,0)∈closure (fits B a f b) := by
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨X,hX,Y,hY,hsub⟩ := mem_nhds_prod_iff.mp hV
  let W : Set (Hopf.Charts 3) := univ ×ˢ Y
  have hW : W ∈ 𝓝 ((model p,vertex p),0) := mem_nhds_prod_iff.mpr ⟨univ,univ_mem,Y,hY,Subset.rfl⟩
  obtain ⟨R,hR,hl⟩ := Hopf.sampled B (point_trace h) (point_zero' h) W hW
  have ht := u.toFleet.toParcel.tail_lands
  have hh := u.fields.mono_left Peak.tail_le
  rw [u.here,u.atV] at ht
  rw [u.here] at hh
  obtain ⟨n,hx,hc,hp,hi⟩ := ((hh.eventually hX).and ((ht.eventually hl).and
    ((u.petite h hs hR).and (ha.match u.toFleet)))).exists
  obtain ⟨r,hr,hy,he⟩ := hc ((evalu ..).symm.trans (u.nests n).low.zero) hp
  refine ⟨(code (u.v n),r),hsub ⟨hx,hy.2⟩,u.docked n,hr,?_⟩
  simpa [target,input,hi,Parcel.arrival] using he

theorem Gate.samples (h : Gate f b p) (hs : Septic p) (ha : Pin p (vertex p) a)
    (B : Half H) {F : Key × ℝ→Patch} (hf : ∀ᶠ z in 𝓝 (code p,0),target B a z=0 → F (z,0)=z.1) :
    (code p,0)∈closure {z∈fits B a f b | F (z,0)=z.1} := by
  obtain ⟨u⟩ := h.arrive (index_tight h.toMark.toArea.toIndex)
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨z,⟨hz,hh⟩,hi⟩ := mem_closure_iff_nhds.mp (u.sample h.toMark hs ha B) _ (inter_mem hV hf)
  exact ⟨z,hz,hi,hh hi.2.2⟩

end Chambers.Ascend.Basin.Vale
