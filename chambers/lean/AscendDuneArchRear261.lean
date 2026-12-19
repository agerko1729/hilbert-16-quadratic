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

theorem Near.no_roof (h:Near f p):¬Nonempty (Roof p.flipped):=by
  rintro ⟨u⟩
  obtain ⟨a,ha,hh⟩ := h.toGood.back_well h.angle
  have hf := ha.region.finite_fixed ((h.toSun.large h.angle).pure_back h.pure)
  obtain ⟨x,hx⟩ := ha.roof_cycle hh u hf (ha.roof_mark hh u hf)
  let C:=p.flipped.flipConjugacy h.toSun.flip.pos.ne'
  have hn:=C.periodic hx.periodic
  have hv:0<(C.map (FourCycles.launch a x)).2:=by
    change p.flipped.flipped.field.PeriodicOrbit (p.flipped.flipPoint '' range hx.L.z) at hn
    rw [p.flipped_flipped h.pos.ne'] at hn
    apply h.drag.top hn
    exact mem_image_of_mem _ hx.launch_mem
  change 0< -(FourCycles.launch a x).2/p.flipped.A at hv
  have hy:0<(FourCycles.launch a x).2:=by simpa [FourCycles.launch] using hx.pos
  exact hv.not_gt (div_neg_of_neg_of_pos (neg_neg_of_pos hy) h.toSun.flip.pos)
theorem push_rear {u:Flight p.flipped} (hr:Rest p) (ht:p.θ<0)
    (hv:0≤a) (hs:0<squeeze p+a):
    ∃l:Lift u,∃r,0<r ∧ ∀y,0<y → r*(1+y)≤1*l.act (turned p (boost p a)) y:=by
  have hk:κ p=0:=by simp [κ,hr.flat]
  have ha:=hr.toSun.pos
  let h:=hr.toSun.large ht
  let l:=Course.rear u h
  apply l.flex hr.toSun.flip (by norm_num) (mul_pos ha hs)
  intro y hy
  have he:l.act (turned p (Course.wind p)) y=0:=by
    simp [l,Course.rear_act u h hy,Course.response,Bautin.Sky.Pull.square,hk]
  have ht:l.act (turned p (boost p a)) y=
      l.act (turned p (Course.wind p)) y+p.A*(squeeze p+a)*y+p.A*a:=by
    simp only [Course.Lift.act,Course.signal,turned,boost,Course.wind,RV,QV,hk]
    ring
  rw [ht,he];linarith only [mul_nonneg ha.le hv]
theorem Before.back (h:Before f g s t) (hs:s<t) (hr:Rest (g t)) (ht:(g t).θ<0)
    (hl:Track g (boost (g t) a) b t) (hv:0≤a) (hh:0<squeeze (g t)+a):
    ¬Nonempty (Flight (g t).flipped):=by
  rintro ⟨u⟩
  obtain ⟨l,r,hp,he⟩:=push_rear (u:=u) hr ht hv hh
  have hu:=hl.flipped hr.toSun.pos
  obtain ⟨x,hx,hw⟩:=((show ∀ᶠx in 𝓝[<] t,x∈Ioo s t from Ioo_mem_nhdsLT hs).and
    (l.trend hu (.inl rfl) hp he)).exists
  have hz:=h _ (Ioo_subset_Ico_self hx)
  exact hz.no_roof (l.roof (hz.toSun.flip.large hz.angle) (hu.q x) (hu.C x)
    (fun y hy=>by simpa only [one_mul] using hw y hy))
end Arch
end Chambers.Ascend.Dune
