import SkiesLineHeat261

/-! At the third aligned field the transverse multiplier
has an elementary, pole-free flux primitive in the upper
region reached by a closed chain. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge
open Chambers.Affine Chart Wheel
def post : Model := ⟨1,3,-3⟩
namespace Post
variable {w : ℝ→Space} {t : ℝ} {p : Space} {S:Set Space}
def rho (x:ℝ) := 4+x^2
def R (p:Space) := v p+rho (X p)
theorem rho_pos (x:ℝ) : 0<rho x := by unfold rho;positivity
theorem cR (hy : Y p≠0) : ContinuousAt R p := (cv hy).add (continuousAt_const.add ((cX hy).pow 2))
theorem dR (ht : HasDerivAt w (compact post.F (w t)) t) (hy : Y (w t)≠0) :
    HasDerivAt (R ∘ w) ((Y (w t)*X (w t))*R (w t)+5*Y (w t)*X (w t)^2) t := by
  apply ((post.dv ht hy).add (((post.dX ht hy).pow 2).const_add 4)).congr_deriv
  unfold R rho Model.run Model.force Model.a Model.b post
  dsimp;ring
theorem follows (ht : Trajectory post.F w) (hy : ∀u,0<Y (w u)) {s : ℝ} (hs : 0<R (w s)) (hst : s≤t) : 0<R (w t) := by
  let a := fun u=>Y (w u)*X (w u)
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun u=>
    ht.cont.fst.snd.continuousAt.mul ((cX (hy u).ne').comp ht.cont.continuousAt)
  let f := fun u=>Barrier.scale a u*R (w u)
  have hh u : HasDerivAt f (Barrier.scale a u*(5*Y (w u)*X (w u)^2)) u :=
    Barrier.weighted_rate ha (dR (ht.ode u) (hy u).ne')
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t=>(hh t).differentiableAt)
    intro t
    rw [(hh t).deriv]
    exact mul_nonneg (Barrier.scale_pos _ _).le (mul_nonneg (mul_pos (by norm_num) (hy t)).le (sq_nonneg _))
  exact pos_of_mul_pos_right ((mul_pos (Barrier.scale_pos _ _) hs).trans_le (hm hst)) (Barrier.scale_pos _ _).le

theorem proper (hr : Ribbon post.F mark S) (hu : upper S) : ∀p∈S,0<R p := by
  obtain ⟨p,hp,hs,hx,_⟩ := witness hr hu
  have hm : 0<R p := add_pos (div_pos (mul_pos hx hs) (sq_pos_of_pos (hu _ hp))) (rho_pos _)
  rcases hr with ⟨w,T,hw,_,rfl⟩|⟨N,hn,rfl⟩
  · obtain ⟨s,rfl⟩ := hp
    rintro _ ⟨t,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ((s-t)/T)
    rw [div_lt_iff₀ hw.pos] at hn
    have he := follows hw.toTrajectory (fun u=>hu _ (mem_range_self u)) hm
      (show s≤t+(n:ℝ)*T by linarith only [hn])
    simpa only [←nsmul_eq_mul,hw.periodic.nsmul n t] using he
  have hk (q:Space) (hq : q∈N.knots) : 0<R q := by
    have hv := N.isSaddle hq
    have hd : HasDerivAt (fun _:ℝ=>q) (compact post.F q) 0 := by rw [hv.2.1];exact hasDerivAt_const _ _
    have hh : -Y q*v q=0 := (post.dX hd (hu _ (N.knot_mem hq)).ne').unique (hasDerivAt_const _ (X q))
    have hp := (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (hu _ (N.knot_mem hq)).ne')
    rw [R,hp,zero_add];exact rho_pos _
  rintro _ (h|⟨a,b,z,h,t,rfl⟩)
  · exact hk _ h
  have hh := ((cR (hu _ (N.knot_mem h.left)).ne').tendsto.comp h.start).eventually (eventually_gt_nhds (hk _ h.left))
  obtain ⟨s,hs,hp⟩ := ((eventually_le_atBot t).and hh).exists
  exact follows h.orbit (fun u=>hu _ (N.track_mem h u)) hp hs

def density (x:ℝ) := post.force x/(rho x)^3
def rest (x:ℝ) := ∫ u in 0..x, density u
def heat (p:Space) := -(v p^2/(2*rho (X p)*(R p)^2)+rest (X p))
def term (p:Space) :=
  (R p)^2+(R p)*(rho (X p))+(rho (X p))^2
def burn (p:Space) := 5*Y p*(X p)^2*(v p)^2*term p/((rho (X p))^3*(R p)^3)
theorem drest (x:ℝ) : HasDerivAt rest (density x) x := by
  have hc : Continuous density := by
    exact (show Continuous post.force by unfold Model.force;fun_prop).div
      ((show Continuous rho by unfold rho;fun_prop).pow 3) (fun x=>pow_ne_zero _ (rho_pos x).ne')
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
theorem dheat (ht : HasDerivAt w (compact post.F (w t)) t) (hy : Y (w t)≠0) (hr : 0<R (w t)) :
    HasDerivAt (heat ∘ w) (burn (w t)) t := by
  have hx := post.dX ht hy
  have hv := post.dv ht hy
  have he := (drest (X (w t))).comp t hx
  have hh := ((((hx.pow 2).const_add 4).const_mul 2).mul ((dR ht hy).pow 2))
  have hn : 2*rho (X (w t))*(R (w t))^2≠0 := (mul_pos (mul_pos two_pos (rho_pos _)) (sq_pos_of_pos hr)).ne'
  apply ((((hv.pow 2).div hh hn).add he).neg).congr_deriv
  simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply]
  unfold burn term density Model.run Model.force Model.a Model.b post rho
  field_simp
  unfold R rho;ring

theorem positive (hr : 0<R p) : 0<term p := by unfold term;have :=rho_pos (X p);positivity
theorem signed (hr : Ribbon post.F mark S) (hu : upper S) : Charge post.F S heat burn := by
  have h := proper hr hu
  refine ⟨fun p hp=>?_,fun _ _ hw ht=>dheat ht (hu _ hw).ne' (h _ hw),fun p hp=>?_⟩
  · have hx := cX (hu p hp).ne'
    have hv := cv (hu p hp).ne'
    have ht := cR (hu p hp).ne'
    have hp := h p hp
    have hc : ContinuousAt (fun p=>rest (X p)) p := (drest _).continuousAt.comp hx
    unfold heat rho
    fun_prop (disch:=positivity)
  have hp' := h p hp
  have hy : 0<Y p := hu p hp
  have hh := rho_pos (X p)
  have hv := positive hp'
  unfold burn;positivity

theorem excludes (hr : Ribbon post.F mark S) (hu : upper S) : False := by
  obtain ⟨p,hp,hs,hx,hy⟩ := witness hr hu
  have hY : 0<Y p := hu p hp
  have hX : 0<X p := sub_pos.mpr ((one_lt_div hY).mpr hy)
  have hv : 0<v p := div_pos (mul_pos hx hs) (sq_pos_of_pos hY)
  have he := (signed hr hu).ribbon hr hp
  have hh := rho_pos (X p)
  have hp' := proper hr hu p hp
  have hc := positive hp'
  exact (show 0<burn p by unfold burn;positivity).ne' he
end Post
end Chambers.Skies.Median.LineBridge