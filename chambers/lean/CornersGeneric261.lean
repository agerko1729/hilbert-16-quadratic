import CornersStrict261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Corners
open Chambers.Affine
variable {f:Coeff} {m z:Plane} {G:Set Plane}
open Offset (Raw)
open Ascend (alternate_raw rawOf spec_raw score_down)
variable {n:ℕ}
variable {p:Raw}

theorem drift (a:ℝ) (k:ℕ) (hk:0<k):
    ∀ᶠ t in 𝓝[>] (0:ℝ),a+t^k≠0:=by
  by_cases ha:a=0
  · subst a
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (add_pos_of_nonneg_of_pos le_rfl (pow_pos ht _)).ne'
  have hc:Continuous (fun t:ℝ=>a+t^k):=by fun_prop
  have h:Tendsto (fun t:ℝ=>a+t^k) (𝓝[>] 0) (𝓝 a):=by
    simpa [zero_pow hk.ne'] using ((hc.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
  exact h.eventually (eventually_ne_nhds ha)
theorem Found.tend (h:Found n p m):
    Tendsto (fun t:ℝ=>((push p m t).make,shift m t)) (𝓝[>] 0) (𝓝 (p.make,m)):=by
  have hc:Continuous (fun t:ℝ=>((push p m t).make,shift m t)):=by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i <;>simp [Raw.make,push] <;>fun_prop
    unfold shift;fun_prop
  simpa [restore h.zero,shift] using ((hc.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
theorem Found.strict (h:Found n p m):
    ∃ u a,Strict n u a ∧ JoinedIn U p.make u.make:=by
  have ht:Continuous (fun e:Coeff×Plane=>tr e.1 e.2):=by unfold tr;fun_prop
  have hb:=h.tend.eventually ((Capture.upper p.make h.reg).mark h.reg h.zero)
  have he:=h.tend.fst_nhds.eventually (Duet.Hyper.near_join h.reg)
  have hv:∀ᶠ t in 𝓝[>] (0:ℝ),Strict n (push p m t) (shift m t) ∧ JoinedIn U p.make (push p m t).make:=by
    filter_upwards [hb,he,h.uphill,drift m.1 1 (by decide),drift p.B 2 (by decide),
      ((ht.tendsto _).comp h.tend).eventually (Ioi_mem_nhds h.source)] with t hb he hs hx hy hw
    rw [pow_one] at hx
    have hm:=pushed p m t
    have hk:1+2*p.q≠0:=by linarith [h.left]
    exact ⟨⟨⟨he.target_mem,hm,hw,(hb hm).trans h.count,h.upper,h.left,h.right,hs.le⟩,hs,
      mul_ne_zero (mul_ne_zero hy hk) (mul_ne_zero (neg_ne_zero.mpr hx) h.upper.ne')⟩,he⟩
  obtain ⟨t,hv⟩:=hv.exists
  exact ⟨_,_,hv⟩
end Chambers.Corners