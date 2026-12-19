import AscendDuneGladeTight261
import AscendDuneGladeCeiling261
import AscendDuneBraidPin261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

structure Pin (f:Coeff) (p:Params) (m:Plane) (x:ℝ):Prop extends Edge p m x where
  safe:¬circuit (model p)
  flat:deriv (Δ p m) x=0
  touch:Touch 2 true f (codeP p)
def lower (p:Params) (t:ℝ):={p with e:=p.e-t}
theorem lower_zero (p:Params):lower p 0=p:=by simp [lower]
theorem lower_reg (p:Params):Continuous (fun t=>codeP (lower p t)):=by
  unfold Shelf.code lower Ascend.height ceiling Ascend.base Params.t;dsimp;fun_prop
theorem lower_sun (w:Sun p) (t:ℝ):Sun (lower p t):=⟨w.pos,w.left,w.right,w.down,w.gap⟩
theorem lower_press (w:Sun p) (ht:0<t):Warmer (lower p t) p ∧ Warmer p.flipped (lower p t).flipped:=by
  refine ⟨⟨rfl,rfl,rfl,fun hy=>?_⟩,⟨rfl,rfl,rfl,fun hy=>?_⟩⟩
  · exact add_lt_add_left (mul_lt_mul_of_pos_right (sub_lt_self _ ht) hy) _
  exact add_lt_add_left (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (neg_lt_neg (sub_lt_self _ ht)) w.pos) hy) _
theorem lower_force (p:Params) (t y:ℝ):(lower p t).R y=p.R y-t*y:=by
  simp only [Params.R,Params.xNull_eq,lower,Params.t];ring
theorem reaches_pin (h:Backing 2 true c m z) (ht:c.θ<0) (hf:Visit f (model c)):
    ∃p m x,Pin f p m x:=by
  obtain ⟨P,hP⟩:=Gulf.start h (by decide) ht
  let t:=c.e-minE c+1
  have ht':0<t:=by unfold t;linarith only [lower_e hP h.toSun]
  let g:=fun t=>codeP (lower c t)
  have hp:Continuous g:=lower_reg c
  have hh:Stays 2 true f (param (g 0)):=by simp only [g,lower_zero,Shelf.recover];exact ⟨⟨_,_,h⟩,hf⟩
  by_contra! hn
  have hst:∀r∈Icc 0 t,Stays 2 true f (param (g r)):=by
    apply Duets.forever (Q:=fun r=>Stays 2 true f (param (g r))) hh
    · exact fun _ _ hh=>(hp.continuousAt.eventually hh.near).mono fun _ hh _=>hh
    intro r hr h₀
    have hu:=attached_left hr.1 hp.continuousAt h₀
    let p:=lower c r
    have hA:0<p.α:=by
      have hv:p.R p.A<0:=by rw [show p.A=c.A from rfl,lower_force];linarith only [hP.front,mul_pos hr.1 h.pos]
      exact div_pos (neg_pos.mpr hv) (add_pos zero_lt_one h.pos)
    have hb:Fence.Two.Below p:=by
      intro y hy
      rw [lower_force]
      linarith only [hP.below y hy,mul_neg_of_pos_of_neg hr.1 hy.2]
    have hE:∃ᶠv in 𝓝 (codeP p),Rig 2 true (param v)∧(param v).θ<0:=by
      apply ((hp.continuousAt (x:=r)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio r))).frequently
      apply Filter.Eventually.frequently
      filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
      exact ⟨(h₀ s (Ioo_subset_Ico_self hs)).1,ht⟩
    obtain ⟨m,w,h₂⟩:=desk_of_touch (lower_sun h.toSun r) ht hA hb hE
    let hG:Good p:=w.toGood
    have hS:¬circuit (model p):=by
      intro hv
      obtain ⟨h₁,h₂⟩:=lower_press h.toSun hr.1
      exact (hG.toSun.emits hG.pure hv).elim (h.toGlass.down_clear ht h.falls₂ h₁) (h.back_clear ht h₂)
    have h₃:Hard p m:=by
      intro x hx hN
      exact hn p m x ⟨⟨hG,ht,h₂,hx,hN.ge⟩,hS,hN,hu⟩
    have hv:=hG.regular w.well.upper w.well.zero h₂.ne hS h₃ (fun _ _=>w.shape.choose_spec.back)
    apply Stays.limit _ hu
    exact Good.known (by simpa [g,p] using hG) w.well.upper (by simpa [g,p] using w.well.zero) hu.rig
      (by simpa [g,p] using hv) (by simpa [g,p,side] using h₂)
  have he:Rig 2 true (lower c t):=by simpa [g] using (hst t ⟨ht'.le,le_rfl⟩).1
  obtain ⟨_,_,j⟩:=edge he ht
  have hj:=lower_e j.rail.choose_spec j.toSun
  change minE c<c.e-t at hj
  unfold t at hj
  linarith only [hj]

end Glade

end Chambers.Ascend.Dune
