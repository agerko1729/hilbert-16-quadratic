import AscendDuneCourseLinear261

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

theorem stored {v b:ℝ→ℝ} (hc:ContinuousAt v t) (hb:ContinuousAt b t)
    (hu:∀ᶠu in 𝓝[<] t,0<v u ∧ ∃d,HasDerivAt v d u ∧ b u*v u≤d):0<v t:=by
  let k:=b t-1
  have hh:∀ᶠu in 𝓝[<] t,0<v u ∧ ∃d,HasDerivAt v d u ∧ k*v u≤d:=by
    refine (hu.and ((hb.eventually_mem (Ioi_mem_nhds (show k<b t by dsimp [k];linarith))).filter_mono
      nhdsWithin_le_nhds)).mono ?_
    rintro u ⟨⟨hp,d,hd,hv⟩,hk⟩
    exact ⟨hp,d,hd,(mul_le_mul_of_nonneg_right hk.le hp.le).trans hv⟩
  obtain ⟨l,hl,hb⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨u,hu,ht⟩:=exists_between (show l<t from hl)
  let w:=fun s=>v s*Real.exp (s*(-k))
  have hd (x:ℝ) (hx:x∈Ico u t):∃d,HasDerivAt w d x ∧ 0≤d:=by
    obtain ⟨hp,d,hd,hv⟩:=hb ⟨hu.trans_le hx.1,hx.2⟩
    refine ⟨(d-k*v x)*Real.exp (x*(-k)),?_,mul_nonneg (sub_nonneg.mpr hv) (Real.exp_pos _).le⟩
    apply (hd.fun_mul ((hasDerivAt_id' x).mul_const (-k)).exp).congr_deriv
    ring
  have hm:MonotoneOn w (Icc u t):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      rcases hx.2.eq_or_lt with rfl|he
      · apply ContinuousAt.continuousWithinAt
        unfold w;fun_prop
      exact (hd x ⟨hx.1,he⟩).choose_spec.1.continuousAt.continuousWithinAt
    · rw [interior_Icc];exact fun x hx=>(hd _ (Ioo_subset_Ico_self hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    obtain ⟨d,hd,hv⟩:=hd _ (Ioo_subset_Ico_self hx)
    rwa [hd.deriv]
  have hp:0<w u:=mul_pos (hb ⟨hu,ht⟩).1 (Real.exp_pos _)
  exact pos_of_mul_pos_left (hp.trans_le (hm ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht.le)) (Real.exp_pos _).le

def course (p:Params) (z:Plane):Plane:=
  (1,z.2*(1+z.2)/((z.1-z.2)*(1+p.q-p.k*z.1)))
theorem sail (h:Sun p) (ht:t∈Ioo (0:ℝ) 1) (hy:y<t):
    ∃z:ℝ→Plane,z t=(t,y) ∧ ∀ᶠu in 𝓝 t,HasDerivAt z (course p (z u)) u:=by
  have ha:0<1+p.q-p.k*t:=(div_pos_iff_of_pos_right (add_pos zero_lt_one ht.1)).mp (speed_pos h ht)
  have hh:ContDiffAt ℝ 1 (course p) (t,y):=by
    have hv:=sub_pos.mpr hy
    unfold course;fun_prop (disch:=positivity)
  obtain ⟨r,hr,ε,hε,h⟩:=hh.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt t
  obtain ⟨z,he,hd⟩:=h (t,y) (Metric.mem_closedBall_self hr.le)
  exact ⟨z,he,(show ∀ᶠu in 𝓝 t,u∈Ioo (t-ε) (t+ε) from Ioo_mem_nhds (by linarith) (by linarith)).mono hd⟩
end Course
end Chambers.Ascend.Dune
