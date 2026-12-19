import AscendDuneArchWave261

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

open Shelf (room)
def walk (p:Params) (x:ℝ):=p.A+(port p-p.A)*x
def breadth (p:Params) (x:ℝ):=width p (walk p x)
def value (p:Params) (x:ℝ):=(p.q*walk p x-p.k)*breadth p x+p.k*(1+walk p x)^2*p.θ
@[simp] theorem walk_start (p:Params):walk p 0=p.A:=by simp [walk]
@[simp] theorem walk_stop (p:Params):walk p 1=port p:=by simp [walk]
theorem place (h:Sun p) (ht:t∈Icc (0:ℝ) 1):0<walk p t:=by
  unfold walk
  rcases le_total p.A (port p) with hd|hd
  · exact add_pos_of_pos_of_nonneg h.pos (mul_nonneg (sub_nonneg.mpr hd) ht.1)
  linarith only [port_pos h,mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr hd)]
theorem depth (h:Sun p) (x:ℝ):room p (walk p x)=p.k*(port p-p.A)*(1-x):=by
  rw [room_id h];unfold walk;ring
theorem travel (h:Sun p) (hx:0<walk p x):ContinuousAt (breadth p) x :=
  (regular h hx).comp (by unfold walk;fun_prop)
theorem value_reg (h:Sun p) (ht:t∈Icc (0:ℝ) 1):ContinuousAt (value p) t:=by
  have hu:=travel h (place h ht)
  unfold value walk;fun_prop
theorem grade_zero (h:Sun p) (hp:room p p.A≠0) (ht:p.θ<0) (hb:0<p.β)
    (hs:0<Ascend.score p):∃t∈Ioo (0:ℝ) 1,value p t=0 ∧
      (∀x∈Ico 0 t,0<value p x) ∧ ∀x∈Icc 0 t,0<breadth p x:=by
  have h₀:0<value p 0:=by simpa [value,breadth,initial hp,Ascend.score] using hs
  have h₁:value p 1<0:=by
    rw [value,breadth,walk_stop,finish h]
    have ha:=port_pos h
    have hq:=h.left
    have hk:=h.k_pos
    linarith only [mul_neg_of_pos_of_neg (show 0<(p.q+2*p.k+p.k*port p)*port p by positivity) ht]
  have hc:ContinuousOn (value p) (Icc (0:ℝ) 1):=fun _ hx=>(value_reg h hx).continuousWithinAt
  have hz:IsCompact (Icc (0:ℝ) 1 ∩ value p ⁻¹' Iic 0):=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t,⟨⟨hT,hT'⟩,hv⟩,hm⟩:=hz.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,h₁.le⟩
  have he:value p t=0:=by
    obtain ⟨x,hx,he⟩:=intermediate_value_Icc' hT (hc.mono (Icc_subset_Icc_right hT')) ⟨hv,h₀.le⟩
    rwa [le_antisymm hx.2 (hm ⟨⟨hx.1,hx.2.trans hT'⟩,he.le⟩)] at he
  have hs:∀x∈Ico 0 t,0<value p x:=fun x hx=>lt_of_not_ge fun h=>hx.2.not_ge (hm ⟨⟨hx.1,hx.2.le.trans hT'⟩,h⟩)
  refine ⟨t,⟨lt_of_le_of_ne hT (fun he'=>h₀.ne' (he'.symm ▸ he)),lt_of_le_of_ne hT'
    (fun he'=>h₁.ne (he' ▸ he))⟩,he,hs,?_⟩
  intro x hx
  by_contra! hn
  have hb':0<breadth p 0:=by simpa [breadth,initial hp] using hb
  have hg:ContinuousOn (breadth p) (Icc 0 x):=fun _ hu=>
    (travel h (place h ⟨hu.1,hu.2.trans (hx.2.trans hT')⟩)).continuousWithinAt
  obtain ⟨z,hz,hr⟩:=intermediate_value_Icc' hx.1 hg ⟨hn,hb'.le⟩
  have ht':z≤t:=hz.2.trans hx.2
  have hZ:0≤value p z:=ht'.eq_or_lt.elim (fun h=>by rw [h,he]) (fun h=>(hs _ ⟨hz.1,h⟩).le)
  have ha:=place h ⟨hz.1,ht'.trans hT'⟩
  have hk:=h.k_pos
  rw [value,hr,mul_zero,zero_add] at hZ
  exact hZ.not_gt (mul_neg_of_pos_of_neg (by positivity) ht)
end Arch
end Chambers.Ascend.Dune
