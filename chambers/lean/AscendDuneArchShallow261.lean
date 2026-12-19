import AscendDuneArchStep261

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
theorem breeze_force (p:Params) (y:ℝ):power p (breeze p) y= -squeeze p*y:=by
  rw [←boost_zero,boost_force,zero_mul,add_zero]
def High (c:Params):=Channel.Lane c ∧ c.α=0 ∧ 0≤Ascend.score c
theorem High.lo (h:High c) : 0<Dune.Stream.lo c:=taller h.1.toSun
  (tall h.1.toSun h.1.turn h.1.away h.2.2).le
def Boosted (p:Params) (d:Base):=∃v,0≤v∧d=boost p v
theorem polar {d':Base} (h:High c) (hb:Boosted c d') (hy:y<0):0≤power c d' y:=by
  obtain ⟨v,hv,rfl⟩:=hb
  rw [boost_force]
  have hs:0≤squeeze c:=div_nonneg h.2.2 (mul_nonneg h.1.pos.le (add_pos zero_lt_one h.1.pos).le)
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs) hy.le)
    (mul_nonneg hv (sub_pos.mpr (hy.trans h.1.pos)).le)
theorem Before.proper (h:Before f g s t) (hs:s<t)
    (hl:∀x∈Icc s t,Local g speed d x)
    (hu:∀x∈Icc s t,High (g x) ∧ Boosted (g x) (d x)): Good (g t):=by
  have hk:High (g t):=(hu _ ⟨hs.le,le_rfl⟩).1
  apply hk.1.bay (hk.1.front hk.lo.le)
  apply h.exit hs hk.1 hl
  intro x hx y hy
  obtain ⟨hv,hz⟩:=hu _ (Ico_subset_Icc_self hx)
  exact polar hv hz hy.2
theorem moving (h:Rest p) (ht:p.θ<0) (he:Shelf.room p p.A≠0) (hs:0<Ascend.score p):
    ∃t∈Ioo (0:ℝ) 1, Ascend.score (line p t)=0 ∧
      (∀x∈Ico 0 t,0<Ascend.score (line p x)) ∧
      ∀x∈Icc 0 t,High (line p x) ∧ Local (line p) (velocity p) (fun u=>breeze (line p u)) x:=by
  obtain ⟨t,hu,ht',hv,hb⟩:=grade_zero h.toSun he ht h.away hs
  have hh (x:ℝ) (hx:x∈Icc 0 t):x∈Ico (0:ℝ) 1:=⟨hx.1,hx.2.trans_lt hu.2⟩
  have hf (x:ℝ) (hx:x∈Icc 0 t):Ascend.score (line p x)=value p x:=
    score_line h.toSun (Ico_subset_Icc_self (hh _ hx))
  refine ⟨t,hu,(hf _ ⟨hu.1.le,le_rfl⟩).trans ht',
    fun x hx=>(hf _ (Ico_subset_Icc_self hx)).trans_gt (hv _ hx),fun x hx=>?_⟩
  have ha:=place h.toSun (Ico_subset_Icc_self (hh _ hx))
  refine ⟨⟨sweep_lo h.toSun ha (hb _ hx) ht,(zeros h.toSun ha).1,?_⟩,runs h.toSun he (hh _ hx)⟩
  rw [hf _ hx]
  exact hx.2.eq_or_lt.elim (fun he=>by rw [he,ht']) (fun he=>(hv _ ⟨hx.1,he⟩).le)
theorem low (h:Near f p) (hq:p.q≤1/3):Balance.Home false f:=by
  rcases le_or_gt (Ascend.score p) 0 with hs|hs
  · exact low_fall h hq hs
  have hn: Shelf.room p p.A≠0:=(small_room h.toSun hq (tall h.toSun h.angle h.away hs.le)).ne
  obtain ⟨t,ht,he,_,hh⟩:=moving h.toWeak.rest h.angle hn hs
  let g:=line p
  have ha:Near f (g 0):=by simpa [g,line_zero h.toWeak.rest hn]
  have hz (r:ℝ) (hr:Near f (g r)):=hr.nurture (zone hr.toSun hq hr.angle hr.away)
  have hk:Near f (g t):=by
    apply advance ha ht.1.le (fun x hx=>⟨(hh x hx).2.track.code,by simp [g,line,sweep,chart]⟩)
      (fun x _=>hz x)
    intro x hx hb
    have hX {y:ℝ} (hy:y∈Icc 0 x):y∈Icc 0 t:=⟨hy.1,hy.2.trans hx.2⟩
    obtain ⟨hw,hu⟩:=hh _ (Ioc_subset_Icc_self hx)
    have hv:=hb.proper hx.1 (fun y hy=>(hh _ (hX hy)).2) (fun y hy=>⟨(hh _ (hX hy)).1,0,le_rfl,(boost_zero _).symm⟩)
    have hr:=hv.rest hw.2.1
    refine ⟨hv,h.angle,hr.pole,fun hc=>?_⟩
    rcases hv.toSun.emits hv.pure hc with hc|hc
    · rcases hw.2.2.eq_or_lt with he|he
      · exact soft hr h.angle (.inl hq) he.ge hc
      obtain ⟨l,r,hr,he⟩:=push_front (u:=hc.some) hr h.angle he
      exact avoid hu.track l hv.toSun hr he (hb.hot hx.1 (fun y _=>hz y))
    exact rear hr h.angle (high_quiet hv.toSun h.angle hv.away hq hw.2.2) hc
  exact low_fall hk hq he.le
end Arch
end Chambers.Ascend.Dune
