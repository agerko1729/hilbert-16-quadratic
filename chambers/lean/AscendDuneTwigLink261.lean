import AscendDuneTwigLand261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Twig
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}

open FourCycles.Confinement.Hopf (Bands band_birth inner_sign near_good)
open FourCycles.Confinement (LyapOrder)
variable {b:Bool}

open Design (pressure)
open Knit.Design (setR)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable {d:Plane} {u w:Shelf.Site}

theorem Field.filled (h:Field p b):∃ᶠv in 𝓝 (codeP p),v.1=(p.q,p.C) ∧ Rig 2 b (param v):=by
  intro hn
  obtain ⟨v,hv,he,hz,hg,_⟩:=h.lands hn.eventually_nhds
  obtain ⟨t,ht,hh,hN⟩:=((Sheet.sign_freq b).and_eventually ((Sheet.lift_reg hz).eventually (hg.and hv))).exists
  exact hN ⟨he,hh ht⟩
theorem Field.together (h:Field p b) (hf:Touch 2 b f (codeP p)):
    ∀ᶠv in 𝓝 (codeP p),Rig 2 b (param v)→Stays 2 b f (param v):=by
  obtain ⟨v,_,_,_,hv,g,hg,he⟩:=h.lands (S:=univ) univ_mem
  have ht:Touch 2 b f v:=hg.frequently ((hf.and_eventually he).mono (fun _ hh=>hh.2 f hh.1))
  filter_upwards [he,hg.eventually (ht.nursed hv)] with w he hh hW
  have hp:=he (model (param w)) ⟨hW,.from_join (.refl hW.live)⟩
  exact ⟨hW,(hh hp.1.height).2.trans hp.2.symm⟩
theorem Field.same (h:Field p b) (hf:Touch 2 b f (codeP p)) {g:Coeff} (hg:Touch 2 b g (codeP p)):
    Visit f g:=by
  obtain ⟨v,hv,hw⟩:=(hf.and_eventually (h.together hg)).exists
  exact hv.2.trans (hw hv.1).2.symm
theorem Field.stays (h:Field p b) (hf:Touch 2 b f (codeP p)):
    ∃ᶠv in 𝓝 (codeP p),v.1=(p.q,p.C) ∧ Stays 2 b f (param v):=
  (h.filled.and_eventually (h.together hf)).mono fun _ hw=>⟨hw.1.1,hw.2 hw.1.2⟩
theorem Field.keeps (h:Field p b) (hf:Touch 2 b f (codeP p)):
    ∀ᶠv in 𝓝 (codeP p),Field (param v) b→Touch 2 b f v:=by
  filter_upwards [(h.together hf).eventually_nhds] with v hv hh
  have hk:=hh.filled
  rw [Shelf.record] at hk
  exact (hk.and_eventually hv).mono fun _ hw=>hw.2 hw.1.2
theorem Field.path {S:Set Shelf.Site} (hS:IsPreconnected S) (hr:∀v∈S,Field (param v) b)
    (hu:u∈S) (hw:w∈S) (hf:Touch 2 b f u):Touch 2 b f w:=by
  let T: Set Shelf.Site:={v|Touch 2 b f v}
  have ht:IsClosed T:=by
    have he:T=closure {v|Stays 2 b f (param v)}:=by ext v;exact mem_closure_iff_frequently.symm
    rw [he];exact isClosed_closure

  classical
  let r:=_root_.interior (Sᶜ ∪ T)
  have ha {v} (hv:v∈S) (hh:Touch 2 b f v):v∈r := by
    apply mem_interior_iff_mem_nhds.mpr
    have he:∀ᶠz in 𝓝 v,Field (param z) b→Touch 2 b f z:=by
      simpa using (hr _ hv).keeps (f:=f) (by simpa using hh)
    filter_upwards [he] with x hx
    by_cases hp:x∈S
    · exact Or.inr (hx (hr x hp))
    exact Or.inl hp
  by_contra hn
  obtain ⟨x,hx,hr,ht⟩:=hS r Tᶜ isOpen_interior ht.isOpen_compl
    (fun x hx=>if hh:Touch 2 b f x then Or.inl (ha hx hh) else Or.inr hh)
    ⟨_,hu,ha hu hf⟩ ⟨_,hw,hn⟩
  exact (interior_subset hr).elim (fun hh=>hh hx) ht
end Twig
end Arch
end Chambers.Ascend.Dune
