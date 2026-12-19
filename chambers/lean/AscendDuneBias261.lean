import AscendDuneNear261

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

def move (v : Shelf.Site) (t : ℝ) : Shelf.Site := ((v.1.1,v.1.2+t),v.2)
@[simp] theorem move_zero (v : Shelf.Site) : move v 0=v := by simp [move]
@[simp] theorem move_angle (v : Shelf.Site) (t : ℝ) : (param (move v t)).θ=(param v).θ+t := by
  unfold Params.θ Params.k Shelf.form move;dsimp;ring

def Ordered (n : ℕ) (b e : Bool) := ∀ ⦃c d : Params⦄,Rig n b c → Rig n b d →
  side e c.θ → side e d.θ → Visit (model c) (model d)

def Shared (n : ℕ) (b : Bool) := ∃c d,Rig n b c ∧ Rig n b d ∧ c.θ<0 ∧ 0<d.θ ∧ Visit (model c) (model d)
theorem Rig.bias (h : Rig n b c) (ht : c.θ=0) (e : Bool) :
    ∃d,Stays n b (model c) d ∧ side e d.θ := by
  let v:=codeP c
  have hv : param v=c := Shelf.recover c
  have ha : Stays n b (model c) (param v) := by rw [hv];exact ⟨h,Access.from_join (.refl h.live)⟩
  have hr : Continuous (move v) := by unfold move;fun_prop
  have hm : ∀ᶠ t in 𝓝 (0:ℝ),Stays n b (model c) (param (move v t)) := by
    have hz := hr.tendsto 0
    rw [move_zero] at hz
    exact hz.eventually ha.near
  have hb : ∃ᶠ t in 𝓝 (0:ℝ),side e t := by
    cases e
    · exact (show ∃ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi 0 from eventually_mem_nhdsWithin.frequently).filter_mono nhdsWithin_le_nhds
    exact (show ∃ᶠ t in 𝓝[<] (0:ℝ),t∈Iio 0 from eventually_mem_nhdsWithin.frequently).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hs,h'⟩ := (hb.and_eventually hm).exists
  exact ⟨_,h',by simpa only [move_angle,hv,ht,zero_add] using hs⟩

theorem Rig.shared (h : Rig n b c) (ht : c.θ=0) : Shared n b := by
  obtain ⟨l,hl,htl⟩ := h.bias ht true
  obtain ⟨r,hr,htr⟩ := h.bias ht false
  exact ⟨l,r,hl.1,hr.1,htl,htr,hl.2.symm.trans hr.2⟩
theorem Shared.merge (h : Shared n b) (hl : Ordered n b true) (hr : Ordered n b false) : linked n b := by
  obtain ⟨u,v,hu,hv,htu,htv,hc⟩ := h
  have go {c : Params} (h : Rig n b c) : Visit (model c) (model u) := by
    rcases lt_trichotomy c.θ 0 with ht|ht|ht
    · exact hl h hu ht htu
    · obtain ⟨w,hw,hk⟩ := h.bias ht true
      exact hw.2.trans (hl hw.1 hu hk htu)
    exact (hr h hv ht htv).trans hc.symm
  intro c d m z r t hc hd
  exact (go ⟨_,_,hc⟩).trans (go ⟨_,_,hd⟩).symm

end Chambers.Ascend.Dune
