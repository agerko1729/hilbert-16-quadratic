import AscendDuneArchPort261
import AscendDuneArchAxis261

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
def size (q:ℝ):=4/(3*q-1)
theorem size_pos (hq:1/3<x):0<size x:=div_pos (by norm_num) (by linarith)
theorem size_reg (hq:1/3<x):ContinuousAt size x:=by
  have hn:3*x-1≠0:=by linarith only [hq]
  unfold size;fun_prop (disch:=assumption)
theorem at_port (h:Sun p) (hr:room p p.A=0):p.A=port p:=by
  rw [room_id h] at hr
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left h.k_pos.ne')).symm
theorem station_peak (hs:Sun p) (hq:1/3<p.q) (hr:room p p.A=0):Peak p:=
  ⟨hq,(hierarchy hs hq).2.trans_eq (at_port hs hr).symm⟩
theorem dock_grade (h:Sun p) (hq:1/3<p.q) (hr:room p p.A=0):
    Ascend.score p=(p.q*p.A-p.k)*(p.β-size p.q*(-p.θ)):=by
  rw [score_star h ((station_peak h hq hr).higher h),at_port h hr,locus_port h hq]
  unfold size;ring
theorem station_chart (h:Weak p) (he:Station p):platform (depthW p) p.q (size p.q)=p:=by
  let c:=axis (depthW p) p.q
  have ha:c.A=p.A:=(at_port h.toSun he.2.1).symm
  have hc:c.C=p.C:=restore h.toSun
  have hd:c.θ=p.θ:=by unfold Params.θ Params.k;rw [hc];rfl
  have hh:=he.2.2
  rw [dock_grade h.toSun he.1 he.2.1] at hh
  have hv:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (tail h.toSun ((station_peak h.toSun he.1 he.2.1).higher h.toSun)).ne')
  change point c c.A (size p.q*(-c.θ))=p
  rw [ha,hd,←hv]
  have hu:chart c p.A p.β=chart p p.A p.β:=by unfold chart;rw [hc];rfl
  unfold point;rw [hu,origin h.rest,Shelf.recover]
theorem platform_grade (hz:a∈Ioo (0:ℝ) (1/4)) (hq:x∈Ioo (1/3:ℝ) 1):
    Weak (platform a x (size x)) ∧ Zone (platform a x (size x)):=by
  let p:=platform a x (size x)
  obtain ⟨h,hg,hp,hr,hb⟩:=platform_data hz ⟨by linarith only [hq.1],hq.2⟩ (size_pos hq.1)
  have he:Ascend.score p=0:=by
    rw [dock_grade h.toSun hq.1 hr,hb]
    exact mul_eq_zero_of_right _ (sub_self _)
  exact ⟨port_weak ⟨h,hp,he.ge⟩ ⟨hq.1,hr,he⟩,.inl ((station_peak h.toSun hq.1 hr).guarded h.toSun)⟩
theorem platform_eight (hz:a∈Ioo (0:ℝ) (1/4)) (hq:x∈Icc (1/3:ℝ) (1/2)):
    Weak (platform a x 8) ∧ Zone (platform a x 8):=by
  let p:=platform a x 8
  obtain ⟨h,hg,hp,hr,hb⟩:=platform_data (b:=8) hz ⟨by linarith only [hq.1],by linarith only [hq.2]⟩ (by norm_num)
  have hv:Ascend.score p≤0 ∧ Benign p ∧ Zone p:=by
    rcases hq.1.eq_or_lt with he|he
    · have hp:p.q≤1/3:=he.ge
      have hn:Ascend.score p≤0:=le_of_not_gt fun hh=>
        (small_room h.toSun hp (tall h.toSun h.turn h.away hh.le)).ne hr
      exact ⟨hn,.inl hp,zone h.toSun hp h.turn h.away⟩
    have hm:=station_peak h.toSun he hr
    have hh:Guarded p:=hm.guarded h.toSun
    have ha:8≤size x:=(le_div_iff₀ (by linarith)).mpr (by linarith only [hq.2])
    refine ⟨?_,hh.benign h.toSun,.inl hh⟩
    rw [dock_grade h.toSun he hr,hb]
    exact mul_nonpos_of_nonneg_of_nonpos (tail h.toSun (hm.higher h.toSun)).le
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_right ha (neg_pos.mpr h.turn).le))
  have hu:Quiet p:=by unfold Quiet;rw [hb];linarith only [h.turn]
  refine ⟨⟨hg,h.turn,hp,fun hn=>?_⟩,hv.2.2⟩
  exact (h.toSun.emits hg.pure hn).elim (soft (hg.rest hp) h.turn hv.2.1 hv.1) (rear (hg.rest hp) h.turn hu)
end Arch
end Chambers.Ascend.Dune
