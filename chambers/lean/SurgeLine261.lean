/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import SurgeBook261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
namespace Book
variable (b:Book v) (d:Key)
def path (v d:Key) (s:ℝ):=v+s • d
@[simp] theorem path_zero (v d:Key):path v d 0=v:=by simp [path]
theorem stepping (v d:Key):HasDerivAt (path v d) d 0:=by
  unfold path;simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add v
def run (t:ℝ):=b.z (v,t)
def col (t:ℝ):=fderiv ℝ b.z (v,t) (d,0)
theorem dz (h:t∈Icc 0 (b.τ v)):HasDerivAt b.run ((field v.1.1).eval (b.run t)) t:=by
  rw [field_eval];exact (b.ode t h).self_of_nhds
theorem along (h:t∈Icc 0 (b.τ v)):HasDerivAt (fun s=>b.z (path v d s,t)) (b.col d t) 0:=
  ((b.nice t h).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _
    ((stepping v d).prodMk (hasDerivAt_const 0 t)) (by simp)
private theorem mixed {f:Key×ℝ→Plane} {w:Key×ℝ} {ψ:ℝ→Key×ℝ} {t:ℝ} {u x:Key×ℝ}
    (hs:ContDiffAt ℝ 2 f w) (dψ:HasDerivAt ψ u t) (e:ψ t=w):
    HasDerivAt (fun s=>fderiv ℝ f (ψ s) x) (fderiv ℝ (fderiv ℝ f) w u x) t:=by
  have hc:ContDiffAt ℝ 1 (fderiv ℝ f) w:=hs.fderiv_right (by norm_num)
  have hd:=(hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t x)
theorem rates (h:t∈Icc 0 (b.τ v)):HasDerivAt (b.col d)
    (Retention.jac (field v.1.1) (b.run t) (b.col d t)+vel d.1.1 (b.run t)) t:=by
  have hc:=b.nice t h
  have hs:IsSymmSndFDerivAt ℝ b.z (v,t):=hc.isSymmSndFDerivAt (by simp)
  have h₁:=(stepping v d).prodMk (hasDerivAt_const 0 t)
  have h₂:=(hasDerivAt_const t v).prodMk (hasDerivAt_id' t)
  have hm:=mixed (x:=(d,0)) hc h₂ rfl
  have hn:=mixed (x:=(0,1)) hc h₁ (by simp)
  have hk:Tendsto (fun s:ℝ=>(path v d s,t)) (𝓝 0) (𝓝 (v,t)):=by simpa using h₁.continuousAt.tendsto
  have heq:∀ᶠs in 𝓝 (0:ℝ), fderiv ℝ b.z (path v d s,t) (0,1)=
      (field v.1.1).eval (b.z (path v d s,t))+s • vel d.1.1 (b.z (path v d s,t)):=by
    filter_upwards [hk.eventually (b.ode t h),hk.eventually (hc.eventually (by simp))] with s hu hd
    have hx:=(hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (path v d s)).prodMk (hasDerivAt_id' t))
    rw [show fderiv ℝ b.z (path v d s,t) (0,1)=vel (path v d s).1.1 (b.z (path v d s,t)) from hx.unique hu,field_eval]
    generalize b.z (path v d s,t)=m
    ext <;> simp [vel,hom,path] <;> ring
  have hy:=b.along d h
  have hd:=Retention.field_rate (field v.1.1) hy
  have hf:Differentiable ℝ (vel d.1.1):=by unfold vel hom;fun_prop
  have hy':=(hf _).hasFDerivAt.comp_hasDerivAt 0 hy
  have ht:=hd.add ((hasDerivAt_id' (0:ℝ)).smul hy')
  have hr:=hn.unique (ht.congr_of_eventuallyEq heq)
  simp only [comp_apply,path_zero,zero_smul,one_smul,zero_add] at hr
  rw [hs (0,1) (d,0),hr] at hm
  exact hm
end Book
end Fold
end Chambers.Rock.Surge