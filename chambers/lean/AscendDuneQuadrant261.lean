import AscendDuneTouch261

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
open Metric
variable {e : Bool}
def quadrant (b e : Bool) : Set Shelf.Site := {v | side b v.2.2.2 ∧ side e v.1.2}
def cell (b e : Bool) : Set Shelf.Site := {v | side b v.2.2.2 ∧ side e (param v).θ}
def expose (v : Shelf.Site) : Shelf.Site := ((v.1.1,(param v).θ),v.2)
def restore (v : Shelf.Site) : Shelf.Site := ((v.1.1,2*v.1.2-(param v).θ),v.2)
@[simp] theorem restore_expose (v : Shelf.Site) : restore (expose v)=v := by
  unfold expose restore Params.θ Params.k Shelf.form;dsimp;ring_nf
@[simp] theorem expose_restore (v : Shelf.Site) : expose (restore v)=v := by
  unfold expose restore Params.θ Params.k Shelf.form;dsimp;ring_nf
theorem expose_reg (hq : 0<v.1.1) (hk : v.1.1<1) : ContinuousAt expose v := by
  have ht := sub_pos.mpr hk
  unfold expose Params.θ Params.k Shelf.form;dsimp;fun_prop (disch:=positivity)
theorem restore_reg (hq : 0<v.1.1) (hk : v.1.1<1) : ContinuousAt restore v := by
  have ht := sub_pos.mpr hk
  unfold restore Params.θ Params.k Shelf.form;dsimp;fun_prop (disch:=positivity)

theorem convex_sign {x y a t : ℝ} (hx : side b x) (hy : side b y)
    (ha : 0≤a) (ht : 0≤t) (he : a+t=1) : side b (a*x+t*y) := by
  cases b
  · exact (convex_Ioi (0:ℝ)) hx hy ha ht he
  exact (convex_Iio (0:ℝ)) hx hy ha ht he
theorem quadrant_convex : Convex ℝ (quadrant b e) :=
  fun _ hx _ hy _ _ ha ht he=>⟨convex_sign hx.1 hy.1 ha ht he,convex_sign hx.2 hy.2 ha ht he⟩

def Arrives (n : ℕ) (b e : Bool) (f : Coeff) (v : Shelf.Site) :=
  ∃ᶠ w in 𝓝 v,w∈cell b e ∧ Stays n b f (param w)
def Sustains (n : ℕ) (b e : Bool) (v : Shelf.Site) :=
  ∀ᶠ w in 𝓝 v,w∈cell b e → Rig n b (param w)
theorem Arrives.touch (h : Arrives n b e f v) : Touch n b f v := h.mono fun _ hw=>hw.2

theorem Rig.height (h : Rig n b (param v)) : side b v.2.2.2 := by
  rw [←Shelf.height_form,←height_eq h.sun.range]
  obtain ⟨m,z,h⟩ := h
  cases b
  · exact neg_neg_iff_pos.mp (by simpa only [zero_mul] using
      (div_lt_iff₀ (add_pos zero_lt_one h.pos)).mp (h.toGlass.alpha.1 h.signed))
  exact neg_pos.mp ((div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp (h.toGlass.alpha.2 h.signed))
theorem Touch.arrives (h : Touch n b f v) (hp : Sun (param v)) (he : side e (param v).θ) : Arrives n b e f v := by
  have ht := (expose_reg hp.left hp.right).fst.snd.eventually (side_near he)
  exact (h.and_eventually ht).mono fun _ hw => ⟨⟨hw.1.1.height,hw.2⟩,hw.1⟩

theorem Arrives.united (h : Arrives n b e f v) (hp : Sun (param v)) (hs : Sustains n b e v) :
    ∀ᶠ w in 𝓝 v,w∈cell b e → Stays n b f (param w) := by
  let t:=expose v
  have ht : restore t=v := restore_expose _
  have hc : Tendsto restore (𝓝 t) (𝓝 v) := by rw [←ht];exact restore_reg hp.left hp.right
  have hg := expose_reg hp.left hp.right
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hc.eventually hs)
  let S := ball t r ∩ quadrant b e
  let F := fun z=>model (param (restore z))
  have hb (u) (hu : u∈S) : Rig n b (param (restore u)) := by
    have he : expose (restore u)∈quadrant b e := by rw [expose_restore];exact hu.2
    exact hR hu.1 he
  have hball := hg.eventually_mem (ball_mem_nhds _ hr)
  obtain ⟨y,hy,h₀⟩ := (h.and_eventually hball).exists
  have ha : expose y∈S := ⟨h₀,hy.1⟩
  have hF : ContinuousOn F S := by
    intro z hz
    have hv := (hb z hz).sun
    exact ((Shelf.works (v:=restore z) hv.left).comp (restore_reg hv.left hv.right)).continuousWithinAt
  have hl := (((convex_ball t r).inter quadrant_convex).isPathConnected ⟨_,ha⟩).image' hF
  have hi : F '' S⊆U := image_subset_iff.mpr fun z hz=>(hb z hz).live
  filter_upwards [hball,hs] with w hw hs hu
  have he : expose w∈S := ⟨hw,hu⟩
  have hj := (hl.joinedIn _ (mem_image_of_mem F ha) _ (mem_image_of_mem F he)).mono hi
  simp only [F,restore_expose] at hj
  exact ⟨hs hu,hy.2.2.trans (.from_join hj)⟩

end Chambers.Ascend.Dune
