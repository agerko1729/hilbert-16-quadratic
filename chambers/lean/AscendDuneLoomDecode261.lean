import AscendDuneLoomCompact261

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

namespace Ends
open FourCycles.Saddle
open ChamberFlightConvergence (Shrinks Returns)
open ChamberFlightRadius (euclid)
variable {q:ℕ→Params} {z:ℕ→Plane} {v:ℕ→Base} {r:ℕ→ℝ}

local notation "bp"=>Ascend.base
open Shelf (forcing label)
variable {w:Base} {i:ℝ}

def pin (p:Params) (v:Base):= ((fit p v).field.eval (-4*p.t/3,3*v.1/4)).1
theorem pin_eq (ha:0<w.1):pin p w=(fit p w).R (3*w.1/4):=by
  let q:=fit p w
  have hy:0<3*w.1/4:=by positivity
  have he:q.xNull (3*w.1/4)= -4*p.t/3:=by
    rw [Params.xNull_eq]
    change -w.1*p.t/(3*w.1/4)=_
    field_simp
  unfold pin;rw [←he,Params.field_nullcline _ hy.ne']
theorem pin_soft (h:LargerSide p) (hv:w∈closure (Cover p E)):0≤pin p w:=by
  have hc:Continuous (pin p):=by unfold pin; simp only [fit,Params.field,Field.eval,Poly.eval];fun_prop
  apply closure_minimal _ (isClosed_le continuous_const hc) hv
  rintro v ⟨ha,_,hβ,m,x,j⟩
  obtain ⟨_,hb⟩:=j.box (larger_fit h ha) hβ
  change 0≤pin p v
  rw [pin_eq ha]
  exact (j.short hb (3*v.1/4) ⟨by positivity,by change 3*v.1/4<v.1;linarith⟩).le
theorem decode (h:LargerSide p) (hq:1/3<p.q) (hb:FullBox p b) (hv:w∈closure (Cover p E)):
    ∃b,FullBox (fit p w) b:=by
  obtain ⟨D,hD⟩:=contained (E:=E) h hq
  obtain ⟨s,⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩,rfl⟩:=hD hv
  have hh:1/3<(fit p 0).q:=hq
  rw [ite_eq_left hh] at h₆
  have ha:0<s.1:=by
    apply lt_of_le_of_ne h₀
    intro he
    have hz:s.1=0:=he.symm
    have hZ:s.2.1=0:=by
      rcases h₆.2 with hr|hr
      · rw [hz,mul_zero] at hr
        nlinarith only [hr]
      linarith only [hz,h₂,hr]
    have hs:=pin_soft h hv
    have heq:pin p (lift p s)=(p.q-3)/9*p.t^2:=by
      simp only [pin,lift,fit,Params.field_eval,hz,hZ,Params.t]
      have he:=h.left
      field_simp;ring
    rw [heq] at hs
    have ht:0<p.t:=by unfold Params.t;have :=h.left;positivity
    exact hs.not_gt (mul_neg_of_neg_of_pos (by linarith [h.right]) (sq_pos_of_pos ht))
  have hr:=ha.trans_le h₂
  have h₃':(1+2*idx p)^2≤s.2.2:=h₃
  have hs:0<s.2.2:=by nlinarith only [hb.idx,h₃',sq_nonneg (idx p)]
  let a:Positive.Profile:={ b with A:=s.1,ρ:=s.2.1,S:=s.2.2,A_pos:=ha,ρ_pos:=hr,S_pos:=hs }
  have h':Positive.Represents (fit p (lift p s)) a:=by
    refine ⟨hb.q,rfl,?_⟩
    intro y
    rw [factors hb.hp s ha y,←hb.toRepresents.u_eq]
    rfl
  exact ⟨a,h',h₂,h₃,.inl ⟨h',hq,h₆.1,h₂,h₃,h₆.2⟩⟩
end Ends
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
