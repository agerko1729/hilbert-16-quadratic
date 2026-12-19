import AscendDuneArchPower261
import AscendDuneArchRatio261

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
theorem step_high (h:Near f p) (hq:1/3<p.q) (hs:0<Ascend.score p) (hn:room p p.A≠0):
    ∃t∈Ioo (0:ℝ) 1,Ascend.score (line p t)=0 ∧ Peak (line p t) ∧ Good (line p t) ∧
      ∀x∈Ico 0 t,Near f (line p x) ∧ 0<Ascend.score (line p x):=by
  obtain ⟨t,ht,he,hv,hh⟩:=moving h.toWeak.rest h.angle hn hs
  let g:=line p
  have ha:Near f (g 0):=by simpa [g,line_zero h.toWeak.rest hn]
  have hz (r:ℝ) (hr:r∈Ico 0 t) (hh:Near f (g r)):=hh.power (hv r hr)
  have hback {x:ℝ} (hx:x∈Ioc 0 t) (hb:Before f g 0 x):Good (g x):=by
    have hX {y:ℝ} (hy:y∈Icc 0 x):y∈Icc 0 t:=⟨hy.1,hy.2.trans hx.2⟩
    exact hb.proper hx.1 (fun y hy=>(hh _ (hX hy)).2) (fun y hy=>⟨(hh _ (hX hy)).1,0,le_rfl,(boost_zero _).symm⟩)
  have hk:Before f g 0 t:=by
    intro y hy
    have hY {r:ℝ} (hr:r∈Icc 0 y):r∈Ico 0 t:=⟨hr.1,hr.2.trans_lt hy.2⟩
    apply advance ha hy.1 (fun x hx=>⟨(hh x (Ico_subset_Icc_self (hY hx))).2.track.code,by simp [g,line,sweep,chart]⟩)
      (fun x hx=>hz x (hY hx))
    intro x hx hb
    have hX:=hY (Ioc_subset_Icc_self hx)
    obtain ⟨hw,hu⟩:=hh _ (Ico_subset_Icc_self hX)
    have hl:=hback ⟨hx.1,hX.2.le⟩ hb
    have hr:=hl.rest hw.2.1
    refine ⟨hl,h.angle,hr.pole,fun hc=>?_⟩
    rcases hl.toSun.emits hl.pure hc with hc|hc
    · obtain ⟨l,r,hr,he⟩:=push_front (u:=hc.some) hr h.angle (hv _ hX)
      exact avoid hu.track l hl.toSun hr he (hb.hot hx.1 (fun z hh=>hz z ⟨hh.1,hh.2.trans hX.2⟩))
    have hp:0<squeeze (g x):=div_pos (hv _ hX) (mul_pos hr.pos (add_pos zero_lt_one hr.pos))
    apply hb.back (a:=0) (b:=velocity p x) hx.1 hr h.angle _ le_rfl (by simpa) hc
    rw [boost_zero];exact hu.track
  exact ⟨t,ht,he,peak_line h.toWeak.rest hq h.angle hn hs ht he,
    hback ⟨ht.1,le_rfl⟩ hk,fun x hx=>⟨hk _ hx,hv _ hx⟩⟩
end Arch

end Chambers.Ascend.Dune
