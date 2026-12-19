import AscendDuneArchRun261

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

def minus {u:Flight p} (l:Lift u):Lift u where
  f y:= -l.f y
  g y:= -l.g y
  slope y hy:=by simpa only [neg_div] using (l.slope y hy).fun_neg
  bounded:=by
    obtain ⟨r,hr⟩:=l.bounded
    exact ⟨r,fun y hy=>by simpa using hr y hy⟩

theorem lower_rear {u:Flight p.flipped} (hr:Rest p) (ht:p.θ<0) (hs:Ascend.score p<0):
    ∃l:Lift u,∃r,0<r ∧ ∀y,0<y → r*(1+y)≤1*l.act (turned p (-boost p 0)) y:=by
  have hk:κ p=0:=by simp [κ,hr.flat]
  have ha:=hr.toSun.pos
  have hv:squeeze p<0:=div_neg_of_neg_of_pos hs (mul_pos ha (add_pos zero_lt_one ha))
  let h:=hr.toSun.large ht
  let l:=Course.rear u h
  apply (minus l).flex hr.toSun.flip (by norm_num) (mul_pos ha (neg_pos.mpr hv))
  intro y hy
  have he:l.act (turned p (Course.wind p)) y=0:=by
    simp [l,Course.rear_act u h hy,Course.response,Bautin.Sky.Pull.square,hk]
  have ht:(minus l).act (turned p (-boost p 0)) y=
      -l.act (turned p (Course.wind p)) y-p.A*squeeze p*y:=by
    simp only [Course.Lift.act,Course.signal,turned,boost,Course.wind,RV,QV,hk,minus,Prod.fst_neg,Prod.snd_neg]
    ring
  rw [ht,he];linarith

theorem Before.lower (h:Before f g s t) (hs:s<t) (hr:Rest (g t)) (ht:(g t).θ<0)
    (hl:Track g (-boost (g t) 0) b t) (hh:Ascend.score (g t)<0):
    ¬Nonempty (Flight (g t).flipped):=by
  rintro ⟨u⟩
  obtain ⟨l,r,hp,he⟩:=lower_rear (u:=u) hr ht hh
  have hu:=hl.flipped hr.toSun.pos
  obtain ⟨x,hx,hw⟩:=((show ∀ᶠx in 𝓝[<] t,x∈Ioo s t from Ioo_mem_nhdsLT hs).and
    (l.trend hu (.inl rfl) hp he)).exists
  have hz:=h _ (Ioo_subset_Ico_self hx)
  exact hz.no_roof (l.roof (hz.toSun.flip.large hz.angle) (hu.q x) (hu.C x)
    (fun y hy=>by simpa only [one_mul] using hw y hy))
end Arch
end Chambers.Ascend.Dune
