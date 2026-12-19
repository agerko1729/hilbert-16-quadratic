import AscendDuneSplashBump261
import AscendDuneSplashTravel261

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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

def delta (p c:Params) (d:Base):=(c.A-p.A)/d.1
def cone (p c:Params) (d:Base) (k r M:ℝ):=
  let x:=delta p c d
  x<0 ∧ c.C-p.C-x*k+x*r<0 ∧ c.e-p.e-x*d.2.1+x*r<0 ∧ c.j-p.j-x*d.2.2+x*r+x^2*M<0
theorem cone_near {X:Type*} [TopologicalSpace X] {q:X→Params} {z:X}
    (hb:ContinuousAt (bp ∘ q) z) (hC:ContinuousAt (fun t=>(q t).C) z)
    {r M:ℝ} (hh:cone p (q z) d k r M):∀ᶠw in 𝓝 z,cone p (q w) d k r M:=by
  have hA:ContinuousAt (fun t=>(q t).A) z:=hb.fst
  have he:ContinuousAt (fun t=>(q t).e) z:=hb.snd.fst
  have hj:ContinuousAt (fun t=>(q t).j) z:=hb.snd.snd
  have hD:ContinuousAt (fun t=>delta p (q t) d) z:=by unfold delta;fun_prop
  have h₁:ContinuousAt (fun t=>(q t).C-p.C-delta p (q t) d*k+delta p (q t) d*r) z:=by fun_prop
  have h₂:ContinuousAt (fun t=>(q t).e-p.e-delta p (q t) d*d.2.1+delta p (q t) d*r) z:=by fun_prop
  have h₃:ContinuousAt (fun t=>(q t).j-p.j-delta p (q t) d*d.2.2+delta p (q t) d*r+(delta p (q t) d)^2*M) z:=by fun_prop
  exact (hD.eventually_mem (Iio_mem_nhds hh.1)).and ((h₁.eventually_mem (Iio_mem_nhds hh.2.1)).and
    ((h₂.eventually_mem (Iio_mem_nhds hh.2.2.1)).and (h₃.eventually_mem (Iio_mem_nhds hh.2.2.2))))
theorem Travel.cone (h:Travel g d k a t) {r:ℝ} (hr:0<r) (M:ℝ):
    ∀ᶠx in 𝓝[<] t,cone (g t) (g x) d k r M:=by
  let c:=pace g d t
  have hc:HasDerivAt c a t:=h.hold.paceD
  have h₀:c t=0:=Course.pace_same ..
  have hC:HasDerivAt (fun x=>(g x).C-(g t).C-c x*k+c x*r) (a*r) t:=by
    apply (((h.C.sub_const _).fun_sub (hc.mul_const _)).fun_add (hc.mul_const _)).congr_deriv;ring
  filter_upwards [h.hold.press hr M 1,precedes hC (mul_pos h.hold.pos hr) (by simp [h₀])] with x hx hC
  simp only [one_mul] at hx
  exact ⟨hx.1,hC,hx.2⟩
theorem Press.save (h:Press u k d) (hd:d.1≠0):∃l:Lift u,∃r>0,∃M,∀c:Params,
    LargerSide c→c.q=p.q→cone p c d k r M→ ∃v:Bautin.Sky.Canopy c,v.tangent=l.left (delta p c d):=by
  obtain ⟨l,r,hr,he⟩:=h
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.upper_rem p d B
  refine ⟨l,r,hr,M,fun c hp hq hx=>canopy l hp hq ?_⟩
  let x:=delta p c d
  have ha:c.A=p.A+x*d.1:=by unfold x delta;rw [div_mul_cancel₀ _ hd];ring
  intro y hy
  rw [changed l,l.press (c:={c with C:=p.C}) hq rfl ha hy]
  change _+((c.e-p.e-x*d.2.1)*y+(c.j-p.j-x*d.2.2)+x*l.act d y+x^2*_)<0
  change x<0 ∧ c.C-p.C-x*k+x*r<0 ∧ c.e-p.e-x*d.2.1+x*r<0 ∧ c.j-p.j-x*d.2.2+x*r+x^2*M<0 at hx
  have hR:=hM _ _ _ hy (hB y hy).1 (hB y hy).2
  linarith only [mul_neg_of_neg_of_pos hx.2.2.1 hy,hx.2.2.2,
    mul_neg_of_neg_of_pos hx.2.1 (sq_pos_of_pos hy),mul_nonpos_of_nonpos_of_nonneg hx.1.le (mul_nonneg hr.le hy.le),
    mul_le_mul_of_nonneg_left hR (sq_nonneg x),mul_le_mul_of_nonpos_left (he _ hy) hx.1.le]
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
