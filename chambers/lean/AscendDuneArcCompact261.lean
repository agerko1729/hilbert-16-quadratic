import AscendDuneArcBurst261
import AscendDuneArcLimit261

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
variable {h:Thread p m}

def span (p:Params) (E:ℝ):Set Base:=
  {u|p.A≤u.1 ∧ E≤u.2.1 ∧ 0≤(fit p u).β ∧ ∃z r,Red (fit p u) z r}
theorem bounded_span (w:LargerSide p):closure (span p E)⊆lift p '' fullBody p E:=by
  apply closure_minimal _ ((compact_fullBody p E).image (lift_cont p)).isClosed
  rintro u ⟨ha,he,hβ,m,x,j⟩
  obtain ⟨_,hb⟩:=j.box (larger_fit w (w.pos.trans_le ha)) hβ
  exact hb.inside ha he

theorem upper_low (hb:FullBox p b) (hd:p.q≤1/3):p.A< idx p:=by
  have hv:=hb.radius
  have hi:2≤ idx p:=by
    apply (le_div_iff₀ hb.basic.2.1).mpr
    change 2*p.q≤1-p.q
    linarith only [hd]
  exact hv.trans_le hi
theorem low_pole (w:LargerSide p) (hb:FullBox p b) (hd:p.q≤1/3)
    (hc:Short p) (he:p.field.eval m=0) (ha:p.A≤m.2) (ht:p.field.trace m=0):
    Mismatch p:=by
  obtain ⟨rfl,hα⟩:=wide_vertex w he (w.pos.trans_le ha) ht
  have hr:Rest p:=⟨sky w,hα,hb.beta,(hb.cap_zero w (fun y hy=>(hc y hy).le) he ha).2⟩
  apply mismatch hr w.theta (.inl hd)
  have he: p.A*p.q<p.k:=(lt_div_iff₀ w.left).mp (upper_low hb hd)
  have hk:0<p.k:=hr.toSun.k_pos
  unfold Ascend.score
  linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr he) hr.away,
    mul_nonpos_of_nonneg_of_nonpos (show 0≤p.k*(1+p.A)^2 by positivity) w.theta.le]

theorem compact_low (w:LargerSide p) (hb:FullBox p b) (hd:p.q≤1/3):IsCompact (span p E):=by
  have hsub:=bounded_span (E:=E) w
  have hs:closure (span p E)⊆span p E:=by
    intro u hu
    obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp hu
    have ha:p.A≤u.1:=ge_of_tendsto ht.fst_nhds (Eventually.of_forall (fun n=>(hv n).1))
    have he:E≤u.2.1:=ge_of_tendsto ht.snd_nhds.fst_nhds (Eventually.of_forall (fun n=>(hv n).2.1))
    obtain ⟨B,hB⟩:=hb.decode (hsub hu)
    let q:=fit p u
    have hw:LargerSide q:=larger_fit w (w.pos.trans_le ha)
    choose m r j using fun n=>(hv n).2.2.2
    obtain ⟨z,φ,hφ,hz⟩:=mark_subseq ht hw.infinity (fun n=>(j n).edge.zero)
    obtain ⟨hl,hz',hg,hu⟩:=projection (r:=r ∘ φ) hB hw (ht.comp hφ.tendsto_atTop) hz
      (fun n=>larger_fit w (w.pos.trans_le (hv (φ n)).1)) (fun n=>(hv (φ n)).2.2.1) (fun n=>j (φ n))
    rcases hu with hu|⟨G,P,y,hG,hP,hy,hS⟩
    · exact ((upper_low hB hd).not_ge hu.2).elim
    have hU:0<z.2:=hw.pos.trans_le hg
    have hn:0≤q.field.trace z:=by
      rw [Params.mark_trace hw.hp hU hz',Params.h]
      have ht:0≤z.2-q.A:=sub_nonneg.mpr hg
      positivity
    rcases hn.eq_or_lt with ht|ht
    · exact (Equal.top_miss hw.hp (low_pole hw hB hd hl hz' hg ht.symm) hP.periodic hG).elim
    obtain ⟨r,hx,hj⟩:=seat hz' hU hP hS
    exact ⟨ha,he,hB.beta.le,z,r,hx,hj.trans_ge (sub_nonneg.mpr hy),ht⟩
  rw [←Subset.antisymm hs subset_closure]
  exact ((compact_fullBody p E).image (lift_cont p)).of_isClosed_subset isClosed_closure hsub
end Arc
end Arch

end Chambers.Ascend.Dune
