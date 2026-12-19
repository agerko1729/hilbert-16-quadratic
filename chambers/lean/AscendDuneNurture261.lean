import AscendDuneOver261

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
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Metric
def Nurture (n:ℕ) (b:Bool) (v:Shelf.Site) :=
  ∀ᶠw in 𝓝 v,side b w.2.2.2 → Rig n b (param w)
theorem Touch.nursed (h:Touch n b f v) (hs:Nurture n b v) :
    ∀ᶠw in 𝓝 v,side b w.2.2.2 → Stays n b f (param w) := by
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hs
  let S := ball v r ∩ {w:Shelf.Site|side b w.2.2.2}
  let F := fun w=>model (param w)
  have hb (u) (hu : u∈S) : Rig n b (param u) := hR hu.1 hu.2
  have hball : ∀ᶠw in 𝓝 v,w∈ball v r := ball_mem_nhds _ hr
  obtain ⟨y,hy,h₀⟩ := (h.and_eventually hball).exists
  have ha : y∈S := ⟨h₀,hy.1.height⟩
  have hF : ContinuousOn F S := fun z hz=>(Shelf.works (hb z hz).sun.left).continuousWithinAt
  have hc : Convex ℝ S := (convex_ball v r).inter (fun _ hx _ hy _ _ ha ht he=>convex_sign hx hy ha ht he)
  have hl := (hc.isPathConnected ⟨_,ha⟩).image' hF
  have hi : F '' S⊆U := image_subset_iff.mpr fun z hz=>(hb z hz).live
  filter_upwards [hball,hs] with w hw hs hu
  have he : w∈S := ⟨hw,hu⟩
  have hj := (hl.joinedIn _ (mem_image_of_mem F ha) _ (mem_image_of_mem F he)).mono hi
  exact ⟨hs hu,hy.2.trans (.from_join hj)⟩
theorem height_freq (hv:v.2.2.2=0) : ∃ᶠ w in 𝓝 v,side b w.2.2.2 := by
  intro hn
  obtain ⟨t,h,hz⟩ := ((Sheet.sign_freq b).and_eventually ((Sheet.lift_reg hv).eventually hn)).exists
  exact hz h

theorem Touch.keep (h:Touch n b f v) (hs:Nurture n b v) :
    ∀ᶠw in 𝓝 v,w.2.2.2=0 → Touch n b f w := by
  filter_upwards [eventually_eventually_nhds.mpr (h.nursed hs)] with w hw hv
  exact ((height_freq hv).and_eventually hw).mono fun _ hh=>hh.2 hh.1

theorem Touch.same {g:Coeff} (h:Touch n b f v) (k:Touch n b g v) (hs:Nurture n b v) :
    Visit f g := by
  obtain ⟨w,hw,hk⟩ := (h.and_eventually (k.nursed hs)).exists
  exact hw.2.trans (hk hw.1.height).2.symm

theorem Touch.spread {s:Set Shelf.Site} (hc:IsPreconnected s) (h:Touch n b f v) (hv:v∈s)
    (hk:∀w∈s,w.2.2.2=0 ∧ (Touch n b f w→Nurture n b w)) : ∀w∈s,Touch n b f w := by
  classical
  let t := {w|Touch n b f w}
  have ht : IsClosed t := by
    have he:t=closure {w|Stays n b f (param w)} := by
      ext w;exact mem_closure_iff_frequently.symm
    rw [he];exact isClosed_closure
  let r:=_root_.interior (sᶜ ∪ t)
  have ha {w} (hw:w∈s) (hh:Touch n b f w):w∈r := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hh.keep ((hk w hw).2 hh)] with x hx
    by_cases hp:x∈s
    · exact Or.inr (hx (hk x hp).1)
    exact Or.inl hp
  intro w hw
  by_contra hn
  obtain ⟨x,hx,hr,ht⟩:=hc r tᶜ isOpen_interior ht.isOpen_compl
    (fun x hx=>if hh:Touch n b f x then Or.inl (ha hx hh) else Or.inr hh)
    ⟨_,hv,ha hv h⟩ ⟨_,hw,hn⟩
  exact (interior_subset hr).elim (fun hh=>hh hx) ht
end Chambers.Ascend.Dune
