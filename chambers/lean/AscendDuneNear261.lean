import AscendDuneRows261
import AscendShelf261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}

theorem Sun.near (h : Sun (param v)) : ∀ᶠ w in 𝓝 v,Sun (param w) := by
  have ht : ContinuousAt (fun w => 1+4*(param w).k*(param w).C) v := by
    simp only [Shelf.form,Params.k];fun_prop
  filter_upwards [continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds h.left h.right),
    continuousAt_fst.snd.eventually_mem (Iio_mem_nhds h.down),
    continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds h.pos),
    ht.eventually_mem (Ioi_mem_nhds h.gap)] with w hq hc ha ht
  exact ⟨ha,hq.1,hq.2,hc,ht⟩

theorem side_near {s : ℝ} (h : side b s) : ∀ᶠ t in 𝓝 s,side b t := by
  cases b
  · exact Ioi_mem_nhds h
  exact Iio_mem_nhds h

theorem sign_near (hg : side b (tr f m)) :
    ∀ᶠ w:Coeff × Plane in 𝓝 (f,m),side b (tr w.1 w.2) := by
  have hc : Continuous (fun w:Coeff × Plane=>tr w.1 w.2) := by unfold tr;fun_prop
  exact (hc.tendsto (f,m)).eventually (side_near hg)

theorem solution (hf : Pure f) (hm : vel f m=0)
    {P : Coeff × Plane → Prop} (hP : ∀ᶠ w in 𝓝 (f,m),P w) :
    ∀ᶠ g in 𝓝 f,∃m',vel g m'=0 ∧ P (g,m') := by
  obtain ⟨r,hr⟩ := Zeros.branch_exists hm (hf _ hm).ne'
  have hv : Tendsto r (𝓝 f) (𝓝 m) := by rw [←hr.start];exact hr.continuous
  filter_upwards [hr.solves,(tendsto_id.prodMk_nhds hv).eventually hP] with g hg ht
  exact ⟨_,hg,ht⟩

def Rig (n : ℕ) (b : Bool) (c : Params) := ∃m z,Backing n b c m z
def Stays (n : ℕ) (b : Bool) (f : Coeff) (c : Params) := Rig n b c ∧ Visit f (model c)
theorem Rig.live (h : Rig n b c) : model c∈U := h.choose_spec.choose_spec.live
theorem Rig.sun (h : Rig n b c) : Sun c := h.choose_spec.choose_spec.toSun
theorem Rig.spreads (h : Rig n b (param v)) :
    ∀ᶠ w in 𝓝 v,Rig n b (param w) ∧ JoinedIn U (model (param v)) (model (param w)) := by
  obtain ⟨m,z,h⟩ := h
  let c:= param v
  have hm : vel (model c) m=0 := (evalu _ _).symm.trans h.zero
  have hz : vel (model c) z=0 := (evalu _ _).symm.trans h.other
  have hA := solution h.pure hm
    ((sign_near ((trace _ _) ▸ h.signed)).and
      ((continuousAt_snd.snd.eventually_mem (Ioi_mem_nhds h.up)).and ((Capture.upper _ h.live).mark h.live hm)))
  have hB := solution h.pure hz ((sign_near (b:=true) ((trace _ _) ▸ h.back)).and
    (continuousAt_snd.snd.eventually_mem (Iio_mem_nhds h.low)))
  have he := Shelf.works h.left
  filter_upwards [h.toSun.near,he.eventually (Duet.Hyper.near_join h.live),he.eventually hA,he.eventually hB]
    with w hw hj ht hs
  obtain ⟨a,ha,hr,hu,hn⟩ := ht
  obtain ⟨b',hb,hs,hl⟩ := hs
  exact ⟨⟨a,b',⟨⟨hw,hj.target_mem,Duets.OneEach.same_pure h.pure hj,hu,(evalu _ _).trans ha,
    hl,(evalu _ _).trans hb,(hn ha).trans h.count⟩,by rw [trace];exact hr,by rw [trace];exact hs⟩⟩,hj⟩

theorem Stays.near (h : Stays n b f (param v)) : ∀ᶠ w in 𝓝 v,Stays n b f (param w) :=
  h.1.spreads.mono fun _ hw=>⟨hw.1,h.2.trans (.from_join hw.2)⟩
theorem Stays.limit (h : Rig n b (param v)) (hf : ∃ᶠ w in 𝓝 v,Stays n b f (param w)) : Stays n b f (param v) := by
  obtain ⟨_,ht,hj⟩ := (hf.and_eventually h.spreads).exists
  exact ⟨h,ht.2.trans (.from_join hj.2.symm)⟩
end Chambers.Ascend.Dune
