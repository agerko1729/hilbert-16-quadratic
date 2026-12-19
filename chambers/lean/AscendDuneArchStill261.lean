import AscendDuneArchRear261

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
variable {r:ℝ}
theorem no_still {u:Flight p} (hp:LargerSide p) (l:Lift u) (hr:0<r)
    (he:∀y,0<y → r*(1+y)≤1*l.act 0 y):False:=by
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,hM,hm⟩:=Bautin.Sky.Pull.upper_rem p 0 B
  let x:= -r/M
  have hx:x<0:=div_neg_of_neg_of_pos (neg_neg_of_pos hr) hM
  have hv:x*r+x^2*M=0:=by unfold x;field_simp;ring
  have ha:p.A=p.A+x*(0:Base).1:=by simp
  have hu:Nonempty (Roof p):=by
    apply l.roof (x:=x) hp rfl rfl
    intro y hy
    rw [l.press (d:=0) rfl rfl ha hy]
    have hh:=mul_le_mul_of_nonneg_left (hm _ _ _ hy (hB y hy).1 (hB y hy).2) (sq_nonneg x)
    have he:=mul_le_mul_of_nonpos_left (he _ hy) hx.le
    simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,sub_self,zero_mul,zero_add]
    linarith only [he,hh,hv,mul_neg_of_neg_of_pos hx (mul_pos hr hy)]
  exact Bautin.Sky.Press.no_roof hu.some ⟨u⟩

theorem still (h:Rest p) (hp:Shelf.room p p.A=0):boost p (-rate p)=0:=by
  have hA:=h.toSun.pos
  have hq:=h.left
  have hk:0<1-p.q:=h.k_pos
  have h₀:p.A=(1+p.q)/(1-p.q):=by
    apply (eq_div_iff hk.ne').mpr
    unfold Shelf.room Params.k at hp;linarith only [hp]
  have he:=p.interpolate_e hA h.bank.ne'
  rw [h.pole,sub_zero] at he
  apply Prod.ext
  · change p.direction.A=0
    rw [Shelf.step,hp,zero_div]
  apply Prod.ext
  · change p.direction.e-squeeze p-(-rate p)=0
    unfold squeeze Ascend.score rate Params.direction;dsimp only
    rw [he]
    unfold Params.θ Params.k Params.t
    field_simp
    rw [h₀];field_simp;ring
  change p.direction.j-b₀ p+p.A*(-rate p)=0
  simp only [rate,b₀,lam,Params.direction,←h.ceiling,Ascend.ceiling,he,Params.θ,Params.k,Params.t]
  field_simp
  rw [h₀];field_simp;ring
theorem no_port (h:Rest p) (ht:p.θ<0) (hp:Shelf.room p p.A=0)
    (hs:0≤Ascend.score p):¬Nonempty (Flight p.flipped):=by
  have hh:0< -rate p:=neg_pos.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg h.k_pos (sub_neg.mpr (ht.trans h.away))) h.toSun.pos)
  have hv:0≤squeeze p:=div_nonneg hs (mul_nonneg h.toSun.pos.le (add_pos zero_lt_one h.toSun.pos).le)
  rintro ⟨u⟩
  obtain ⟨l,r,hr,hg⟩:=push_rear (u:=u) h ht hh.le (add_pos_of_nonneg_of_pos hv hh)
  rw [still h hp,show turned p 0=0 by ext <;>simp [turned]] at hg
  exact no_still (h.toSun.flip.large ht) l hr hg
end Arch
end Chambers.Ascend.Dune
