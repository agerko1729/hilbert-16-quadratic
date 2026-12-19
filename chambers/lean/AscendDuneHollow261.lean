import AscendDuneGraphFull261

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
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream.Lowland
variable {t s l:ℝ}

theorem taper (h:Trim c) (hb:c.A<1) (ht:c.α=0) (hk:0≤Rock.K c c.A):Entry c:=by
  have hu:0≤U₁ c:=by rw [←center h.toSun];positivity
  have hf:=curved h.toSun (h.focal hb).2 (h.focal hb).1 hu le_rfl
  refine ⟨fun y hy he=>?_,fun _=>hf⟩
  rw [rise h.toSun h.pos.ne',ht] at hf
  apply h.toCourse.inside (by linarith only [hy]) he hy.ne'
  linarith only [hf,upper_bound h.toSun h.pos hk hy,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.le) hk]

structure Initial (c:Params) (s:ℝ) : Prop extends Rest c where
  lower:lo c<0
  leftPeak:0<s
  rightPeak:s≤c.A
  peak:Rock.K c s=0
  tall:P c s<c.β
theorem small (h:Sun c) (hl:lo c<0):c.A<1:=lt_of_not_ge (fun hh=>hl.not_ge (wide h hh))
theorem initial (h:Land f c) (he:c.α=0) (hl:lo c<0) (hh:Rock.K c c.A≤0):∃s, Initial c s:=by
  have hr:=h.good.rest he
  have hv:0<G c 0:=by unfold G;linarith only [E_pos h.toSun]
  have ha:=h.pos
  have hu:G c c.A≤0:=by rw [G_id ha.ne'];exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
  have hc:Continuous (G c):=by unfold G;fun_prop
  obtain ⟨s,hs,h₀⟩:=intermediate_value_Icc' ha.le hc.continuousOn ⟨hu,hv.le⟩
  have hp:=hs.1.lt_of_ne (fun e=>hv.ne' (e.symm ▸ h₀))
  rw [G_id hp.ne'] at h₀
  have hz:Rock.K c s=0:=(mul_eq_zero.mp h₀).resolve_left (by positivity)
  refine ⟨s,hr,hl,hp,hs.2,hz,?_⟩
  rcases hs.2.eq_or_lt with rfl|hs
  · have hd:= (taper h.toTrim (small h.toSun hl) he hz.ge).2 hr.flat
    rw [rise h.toSun ha.ne',he] at hd;linarith only [hd]
  have hf:0<c.R s:=lt_of_not_ge (fun hn=>(Dune.fall h.good.pure hp hs hn).ne hr.flat)
  rw [force h.toSun hp.ne',he,zero_mul,sub_zero] at hf
  exact sub_neg.mp (neg_of_mul_pos_right hf (sub_nonpos.mpr hs.le))
theorem angle_square (c:Params) (u:ℝ) : (square c c.A u).α=c.α:=by
  change -(square c c.A u).R c.A/(1+c.A)=_
  simp [impact,Params.α]
theorem K_square (c:Params) (u:ℝ) : Rock.K (square c c.A u) c.A=Rock.K c c.A-u:=by
  unfold Rock.K Rock.L Rock.H Params.t square;dsimp;ring

def Pending (f:Coeff):=∃c s, Land f c ∧ 0<c.θ ∧ Initial c s
theorem weak (h:Land f c) (ht:0<c.θ) (he:c.α=0) : Goal f ∨ Pending f:=by
  rcases lt_or_ge (hi c) 0 with hh|hh
  · exact .inl (Graph.reached h ht he hh)
  rcases lt_or_ge (lo c) 0 with hl|hl
  swap;exact .inl (h.mid ht hl hh)
  let k:=Rock.K c c.A
  rcases le_or_gt k 0 with hK|hK
  · obtain ⟨s,hs⟩:=initial h he hl hK
    exact .inr ⟨c,s,h,ht,hs⟩
  have hA:0≤c.R c.A:=(h.good.rest he).flat.ge
  have H (t) (ht:0<t) (ha:t≤c.θ) (hb:t≤k) : Land f (square c c.A t):=by
    apply h.square ht ha le_rfl hh (by simpa using hA)
    intro u hu _
    have hv:=h.toTrim.shift le_rfl ⟨hu.1,hu.2.trans ha⟩ (by simpa using hA)
    apply taper hv (small hv.toSun hl) ((angle_square c u).trans he)
    change 0≤Rock.K (square c c.A u) c.A
    rw [K_square];exact sub_nonneg.mpr (hu.2.trans hb)
  rcases le_or_gt c.θ k with hv|hv
  · exact .inl ((H _ ht le_rfl hv).cross (by rw [direction,sub_self]))
  have hh:=H k hK hv.le le_rfl
  have hi:Rock.K (square c c.A k) c.A≤0:=by rw [K_square];exact sub_nonpos.mpr le_rfl
  obtain ⟨s,hs⟩:=initial hh ((angle_square c k).trans he) hl hi
  exact .inr ⟨_,s,hh,by rw [direction];exact sub_pos.mpr hv,hs⟩
end Stream.Lowland

end Chambers.Ascend.Dune
