import AscendDuneCourseStore261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}

local notation "I" => Ioo (0:ℝ) 1
open MotionEnds (Before)
theorem height_pos (h:Backing n false c m z):0<c.R c.A:=by
  rw [Stream.start h.toSun]
  exact mul_pos (neg_pos.mpr (h.toGlass.alpha.1 h.signed)) (add_pos zero_lt_one h.pos)
theorem rate_neg (hp:Sun c) (he:0<c.R c.A):κ c<0:=div_neg_of_neg_of_pos (neg_neg_of_pos he) hp.pos
theorem Path.low (h:Path p g) (hp:Sun p) (hg:p.θ<0) (ht:t∈I)
    (hh:Before n false f g s t) (hs:s<t):0<(g t).β:=by
  apply div_pos _ (add_pos zero_lt_one (h.sun hp ht.1).pos)
  let z:=fun r:ℝ=>(r,(-1:ℝ))
  have h₁:∀ᶠu in 𝓝 t,HasDerivAt z (course p (z u)) u:=by
    refine Eventually.of_forall fun u=>?_ 
    have he:course p (z u)=(1,0):=by simp [course,z]
    rw [he];exact (hasDerivAt_id' u).prodMk (hasDerivAt_const _ _)
  apply h.stored hp hg ht (by linarith [ht.1]) (.inl (by norm_num)) (z:=z) rfl h₁
  filter_upwards [hh.near hs] with u hu
  obtain ⟨m,z,hb⟩:=hu.1
  exact ⟨(div_pos_iff_of_pos_right (add_pos zero_lt_one hb.pos)).mp hb.good.away,(rate_neg hb.toSun (height_pos hb)).le⟩
theorem Path.high (h:Path p g) (hp:Sun p) (hg:p.θ<0) (ht:t∈I)
    (hh:Before n false f g s t) (hs:s<t) (hy:0<y) (hv:y<t) (hf:p.q*t<(1+p.q)*y):
    0<(g t).R y:=by
  obtain ⟨z,hz,hd⟩:=sail hp ht hv
  apply h.stored hp hg ht hv (.inr hf) hz hd
  have hT:HasDerivAt (fun r=>(z r).1) 1 t:=hd.self_of_nhds.fst
  have hY:ContinuousAt (fun r=>(z r).2) t:=hd.self_of_nhds.continuousAt.snd
  have hX:∀ᶠr in 𝓝[<] t,(z r).1<t:=(precedes (hT.sub_const t) zero_lt_one (by simp [hz])).mono
    fun _ he=>sub_neg.mp he
  have h₁:s<(z t).1:=by rwa [hz]
  have h₂:0<(z t).2:=by rwa [hz]
  have h₃:(z t).2<(z t).1:=by rwa [hz]
  filter_upwards [hX,(hT.continuousAt.eventually_mem (Ioi_mem_nhds h₁)).filter_mono nhdsWithin_le_nhds,
    (hY.eventually_mem (Ioi_mem_nhds h₂)).filter_mono nhdsWithin_le_nhds,
    (hY.eventually_lt hT.continuousAt h₃).filter_mono nhdsWithin_le_nhds] with r hr ha hy hv
  obtain ⟨m,z',hb⟩:=(hh _ ⟨ha.le,hr⟩).1
  have hu: (z r).2 < (g (z r).1).A:=by rwa [h.atA]
  exact ⟨lt_of_not_ge (fun he=>(fall hb.pure hy hu he).not_gt (height_pos hb)),
    (rate_neg hb.toSun (height_pos hb)).le⟩
end Course
end Chambers.Ascend.Dune
