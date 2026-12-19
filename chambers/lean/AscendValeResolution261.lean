import AscendValeProceed261
import AscendValeRaise261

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

open Bautin.Sky.Press (Gains V stroke bill inward)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}
variable {b : Bool} {f : Coeff}

theorem Proceed.ordinary (h : Proceed p a (steering d) c J)
    (hg : Mark p) (hu : 0<Shelf.grade p) (ha : Pin p (vertex p) a)
    (hJ : Core p (vertex p) J) (hc : (c,code p)∈closure (roadbed f b a J))
    (hd : Tangent p d) (hs : Seat p b d) : Course f b p d := by
  obtain ⟨I,hI,hl⟩ := up_test hg hu hJ.1
  rw [←ha.point] at hl
  have ht := (echo_cont hg.toArea.toIndex ha hg.zero (hJ.2.1 I ⟨hI.1,hI.2.le⟩)).eventually_mem (Ioi_mem_nhds hl)
  let F := steering d
  have hk : ∀ᶠ z in 𝓝 (code p,(0:ℝ)),0<z.2 → z.1∈dock f b →
      Core (form (F z)) (a (F z)) J ∧ Under (form (F z)) (a (F z)) I J := by
    have he := (Germ.true_sink hg ha).and ((hJ.stays hg ha).and
      (ht.and (Under.of_core (b:=b) hg.toArea hg.range.1 hg.positive ha)))
    rw [←start d (code p)] at he
    filter_upwards [(forward_reg d (code p,0)).continuousAt.eventually he,
      hs.maintains hg.toArea hd] with z he hs ht hz
    have ht' := he.1 ((depth_same ..).trans_lt (dock_depth hz))
    have hs' := hs ht (.inr hz.2.2)
    exact ⟨he.2.1,he.2.2.2 I J hI he.2.2.1 he.2.1 ht'.2 hs'⟩
  have hv : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((c,code p),0) := by fun_prop
  apply launch hg ha hc (fun _ h=>h.1) hd hs
  filter_upwards [h,hv.eventually (across hk)] with z ho hh hw ht
  obtain ⟨hj,htr,u,he,hl,hr⟩ := hw
  have hi : Midway a F z.1.2 z.2 I J := fun s hs=>(hh s (Ioc_subset_Icc_self hs) hs.1 hj).2
  obtain ⟨hcore,hmid⟩ := hh _ ⟨ht.le,le_rfl⟩ ht hj
  have hw := ho u he hl hr hj.2.1.1 hj.2.1.2.1 htr ht I hi hcore
  exact hcore.breach hI hmid.up (high_test hw hJ.1)

theorem Selected.negative (h : Selected f b p) (hc : p.C<0) : Fold f b p := by
  by_contra hn
  obtain ⟨c,J,_,_,_,hj,_,_,he⟩ := h.challenge hn
  obtain ⟨a,ha⟩ := pin h.1.toMark
  obtain ⟨i,hi,hs⟩ := h.1.raises
  have hg := h.2.1.grows h.1.toMark
  have ht := tangent h.1.toMark i
  have hk := steer_track h.1.toMark.toArea (gust_gain h.1.toMark hi.1 hg) ht
  have hv := hk.proceed (c:=c) (J:=J) ha hc
  exact h.stuck held (Ioo_subset_Ico_self hi) (hv.ordinary h.1.toMark hg ha hj.2.1 (he a ha).1 ht (hs.raised h.1.toMark hi.1 hg))

end Chambers.Ascend.Basin.Vale
