import AscendDuneArchPeak261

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
def Station (p:Params):=1/3<p.q ∧ room p p.A=0 ∧ Ascend.score p=0
theorem port_weak (hc:High p) (he:Station p):Weak p:=by
  let h:=hc.1
  have hp:p.A=port p:=by
    have hr:=he.2.1
    rw [room_id h.toSun] at hr
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left h.toSun.k_pos.ne')).symm
  have hv:Peak p:=⟨he.1,((hierarchy h.toSun he.1).2.trans_eq hp.symm)⟩
  have hu:=h.bay (h.front hc.lo.le) (h.rear he.2.1.ge)
  let hr:=hu.rest hc.2.1
  refine ⟨hu,h.turn,hr.pole,fun hn=>?_⟩
  exact (hu.toSun.emits hu.pure hn).elim (soft hr h.turn ((hv.guarded h.toSun).benign h.toSun) he.2.2.le)
    (no_port hr h.turn he.2.1 hc.2.2)

theorem secure (h:Before f g s t) (hs:s<t) (hl:∀x∈Icc s t,Local g speed d x)
    (hu:∀x∈Icc s t, High (g x) ∧ Boosted (g x) (d x))
    (he:Ascend.score (g t)=0) (hp:Peak (g t)) (hh:0<a) (hd:d t=boost (g t) a):
    Weak (g t):=by
  have hv:=h.proper hs hl hu
  have h₁:High (g t):=(hu _ ⟨hs.le,le_rfl⟩).1
  have ht:=h₁.1.turn
  have hr:=hv.rest h₁.2.1
  refine ⟨hv,ht,hr.pole,fun hn=>?_⟩
  have hz:=hp.guarded hv.toSun
  have hd':= (hl _ ⟨hs.le,le_rfl⟩).track
  rw [hd] at hd'
  exact (hv.toSun.emits hv.pure hn).elim (soft hr ht (hz.benign hv.toSun) he.le)
    (h.back hs hr ht hd' hh.le (by simpa [squeeze,he]))
theorem landing (h:Near f p) (hp:Peak p) (he:Ascend.score p=0):∃c,Near f c∧Station c:=by
  by_cases hm:room p p.A=0
  · exact ⟨p,h,hp.1,hm,he⟩
  let g:=traverse p
  have hh (x:ℝ) (hx:x∈Icc (0:ℝ) 1):=hp.data h.toSun h.angle hx
  have ht:Station (g 1):=by
    refine ⟨hp.1,?_,(hh _ ⟨zero_le_one,le_rfl⟩).2.2.1⟩
    change room p (walk p 1)=0
    rw [depth h.toSun];ring
  have hs:Near f (g 0):=by simpa [g,traverse,locus_start h.toWeak.rest h.angle he]
  refine ⟨g 1,?_,ht⟩
  apply advance hs zero_le_one
  · intro x hx;exact ⟨(hh _ hx).2.2.2.2,by simp [g,traverse,locus,chart]⟩
  · exact fun _ hx hr=>hr.nurture (.inl ((hh _ hx).2.1.guarded hr.toSun))
  intro x hx hb
  rcases hx.2.eq_or_lt with rfl|hv
  · exact port_weak (hh _ ⟨zero_le_one,le_rfl⟩).1 ht
  have hr {y:ℝ} (hy:y∈Icc 0 x):y∈Ico (0:ℝ) 1:=⟨hy.1,hy.2.trans_lt hv⟩
  obtain ⟨hu,hg,he,hk,_⟩:=hh x (Ioc_subset_Icc_self hx)
  apply secure hb hx.1 (fun y hy=>hp.sails h.toSun hm (hr hy)) _ he hg hk rfl
  intro y hy
  obtain ⟨hu,_,_,hk,_⟩:=hh _ (Ico_subset_Icc_self (hr hy))
  exact ⟨hu,_,hk.le,rfl⟩
theorem up (h:Near f p) (hp:Peak p) (he:Ascend.score p≤0):∃c,Near f c∧Station c:=by
  have hz:=hp.guarded h.toSun
  have ha:=hp.higher h.toSun
  have hg:=locus_score h.toSun ha
  have hv: p.β≤star p p.A:=by
    rw [score_star h.toSun ha] at he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (tail h.toSun ha))
  have hh:=h.adjust (.inl hz) (hz.benign h.toSun) he hv hg.le (.inl hz)
  exact landing hh hp hg
end Arch
end Chambers.Ascend.Dune
