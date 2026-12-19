import AscendDuneLinenSeed261
import AscendDuneWoolHome261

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

namespace Linen
open FourCycles Confinement Restoration One.Stable
open Joint
open Motion (col)
open Load (Thread)
variable {L R : ℝ}

def down (v:Shelf.Site) (t:ℝ):Shelf.Site:=(v.1,v.2.1,v.2.2.1,v.2.2.2-t)
@[simp] theorem down_zero (v:Shelf.Site):down v 0=v:=by simp [down]
theorem steady (v:Shelf.Site):Continuous (down v):=by unfold down;fun_prop
theorem up (v:Shelf.Site) (t y:ℝ):cool (param (down v t)) y=param (down v (t-y)):=by
  simp only [cool,Shelf.form,down];congr 1;ring
theorem segment_near {P:Shelf.Site→Prop} (hv:v.2.2.2=0) (h:∀ᶠw in 𝓝 v,P w):
    ∀ᶠw in 𝓝 v,∀x∈Icc 0 w.2.2.2,P (down w x):=by
  have hh:ContinuousAt (fun z:Shelf.Site × ℝ=>down z.1 z.2) (v,0):=by unfold down;fun_prop
  have hw:∀ᶠz:Shelf.Site×ℝ in 𝓝 (v,0),P (down z.1 z.2):=hh.eventually (by simpa)
  obtain ⟨r,hr,he⟩:=prod_radius hw
  filter_upwards [he,continuousAt_snd.snd.snd.eventually_mem (Iio_mem_nhds (hv.trans_lt hr))] with w hw hh x hx
  exact hw x (by rw [abs_of_nonneg hx.1];exact hx.2.trans_lt hh)
def Sheet (p:Params):=p.θ<0∧Ascend.score p<0∧∃m R,Board p m R∧Shield p m
theorem together (h:Near f p) (he:Ascend.score p<0):∀ᶠw in 𝓝 (codeP p),Sheet (param w):=by
  have hr:Rest (param (codeP p)):=by simpa using h.toWeak.rest
  obtain ⟨a,ha,hA,hz,_⟩:=Shelf.branch (v:=codeP p) (b:=vertex (param (codeP p))) hr.left hr.pos hr.zero hr.positive
  have hs:=seed hr (by simpa) hA ha
  obtain ⟨R,hR⟩:=h.drag.deck (m:=vertex p) h.pos h.toWeak.rest.zero
  have hb:Board (param (codeP p)) (a (codeP p)) R:=by simpa [ha]
  have hh:(param (codeP p)).field.trace (a (codeP p))=0:=by rw [ha];exact hr.weak
  have hc:ContinuousAt (fun w:Shelf.Site=>Ascend.score (param w)) (codeP p):=by
    have hq:0<(codeP p).1.1:=h.left
    have hk:0<1-(codeP p).1.1:=h.k_pos
    have ha:0<(codeP p).2.1:=h.pos
    simp only [Ascend.score,Shelf.form,Params.β,Params.R,Params.xNull,Params.θ,Params.k];fun_prop (disch:=positivity)
  filter_upwards [hs,hz,hb.around hA hh.ge,(Arch.steady hr.toSun).1.eventually_mem (Iio_mem_nhds (by simpa using h.angle)),
    hc.eventually_mem (Iio_mem_nhds (by simpa using he))] with w hs hz hb ht he
  exact ⟨ht,he,_,_,hb hz,hs⟩
def Prior (f:Coeff) (v:Shelf.Site) (t:ℝ):=∀x∈Ico 0 t,Stays 1 false f (param (down v x))
theorem Prior.touch (h:Prior f v t) (ht:0<t):Touch 1 false f (codeP (param (down v t))):=by
  rw [Shelf.record];exact attached_left ht (steady v).continuousAt h
theorem Prior.blocks (h:Prior f v t) (ht:0<t) (hs:Good (param (down v t)))
    (hx:Cross (param (down v t)) m x) (hd:deriv (Δ (param (down v t)) m) x=0)
    (hL:L∈Ioo 0 x) (h₀:Δ (param (down v t)) m L<0):False:=by
  obtain ⟨r,hr,hg⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 t from Ioo_mem_nhdsGT ht).and
    (block (f:=f) hs hx hd hL h₀)).exists
  rw [up] at hg
  exact hg (h _ ⟨(sub_pos.mpr hr.2).le,sub_lt_self _ hr.1⟩)
theorem Prior.next (h:Prior f v t) (ht:t∈Ioo 0 v.2.2.2) (hs:Sheet (param (down v t))):
    Stays 1 false f (param (down v t)):=by
  obtain ⟨hθ,_,m,R,hg,hS⟩:=hs
  have hv:=h.touch ht.1
  have hn:0<(param (down v t)).R (param (down v t)).A:=by
    rw [height_eq hg.toSun.range,Shelf.height_form];exact sub_pos.mpr ht.2
  apply Stays.limit _ (by rw [Shelf.record] at hv;exact hv)
  apply Channel.coax hg.toGood hθ hn hg.safe _ hg.top.lower hv
  intro z hy hz hu y hx he
  rw [hg.toSun.upper_eq hg.pure hg.upper hg.zero hy hz] at hu hx he
  obtain ⟨L,hL,h₀⟩:=hS hu _ hx he
  exact h.blocks ht.1 hg.toGood hx he hL h₀
end Linen
end Arch

end Chambers.Ascend.Dune
