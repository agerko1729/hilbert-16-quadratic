import BautinTravel261

/-! Asymptotic tangent of the incoming affine separatrix, obtained
by level barriers on the hemisphere. Endpoint differentiation of
the separatrix with respect to parameters is unnecessary. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p : Params} (u : Flight p)

def off (p : Params) := (p.A-1)/(1+2*p.q)
def dip (p : Params) := g p/(1+p.q)
def rail (p : Params) (m y : ℝ) := m*y+off p-dip p/y
def panel (p : Params) (m : ℝ) (v : Space) :=
  v.1.1*v.1.2-m*v.1.2^2-off p*v.1.2*v.2+dip p*v.2^2
def lift (p : Params) (m : ℝ) (v : Space) :=
  (1+p.q)*v.1.1+(1-p.k*m)*v.1.2+(1-p.A+p.q*off p)*v.2-2*radial (model p) v
def res (p : Params) (m y : ℝ) :=
  (p.C+m-p.k*m^2)*y^2+(p.e+(1-p.A)*m+((2*p.q-1)*m+1)*off p)*y+
    p.j+(1-p.A)*off p+p.q*(off p)^2-m*g p-(2*p.q*m+1)*dip p

theorem residual (h : Upper p) {y : ℝ} (hy : 0<y) (m : ℝ) :
    (vel (model p) (rail p m y,y)).1-
    (m+dip p/y^2)*(vel (model p) (rail p m y,y)).2=res p m y := by
  simp [vel,hom,model,rail,res]
  have hq := h.positive
  dsimp [Params.k,off,dip,g]
  field_simp
  ring

theorem Flight.panel_eq (m t : ℝ) :
    panel p m (u.z t)=(u.z t).2^2*u.y t*(u.x t-rail p m (u.y t)) := by
  have ha := u.above t
  have hb := u.inner t
  unfold panel y x affine rail
  dsimp
  field_simp
  ring

set_option maxHeartbeats 1400000 in
theorem Flight.panel_rate (m t : ℝ) :
    HasDerivAt (panel p m ∘ u.z)
      (lift p m (u.z t)*panel p m (u.z t)+(u.z t).1.2*(u.z t).2^2*res p m (u.y t)) t := by
  have hx := u.arc.orbit.X t
  have hy := u.arc.orbit.Y t
  have hw := u.arc.orbit.W t
  have hd := ((((hx.fun_mul hy).fun_sub ((hy.pow 2).const_mul m)).fun_sub
    ((hy.const_mul (off p)).fun_mul hw)).fun_add ((hw.pow 2).const_mul (dip p)))
  have hq := u.good.positive
  have ha := u.inner t
  apply hd.congr_deriv
  unfold panel lift res compact y affine
  generalize radial (model p) (u.z t)=Q
  simp [model,hom]
  dsimp [off,dip,g,Params.k]
  field_simp
  ring

theorem Flight.order (m k : ℝ) (he : 0<k*res p m 0) :
    ∀ᶠ t in atBot, 0<k*(u.x t-rail p m (u.y t)) := by
  have hc : Continuous (fun v => k*panel p m v) := by unfold panel;fun_prop
  have hl : Continuous (lift p m) := by unfold lift radial hom;fun_prop
  have hL : lift p m west<0 := by simp [lift,radial,hom,model,west];linarith [u.good.upper]
  have hR : Continuous (fun y => k*res p m y) := by unfold res;fun_prop
  have hd (t) := (u.panel_rate m t).const_mul k
  have hv : ∀ᶠ t in atBot, 0<k*panel p m (u.z t) := by
    apply left_rise (fun t => (hd t).differentiableAt)
    · simpa [west,panel,comp_def] using (hc.continuousAt.tendsto.comp u.arc.start)
    filter_upwards [(hl.continuousAt.tendsto.comp u.arc.start).eventually (gt_mem_nhds hL),
      (hR.continuousAt.tendsto.comp u.bottom).eventually (lt_mem_nhds he)] with t ht hh hn
    rw [(hd t).deriv]
    have hg := mul_pos (mul_pos (u.above t) (sq_pos_of_pos (u.inner t))) hh
    have hx := mul_nonneg_of_nonpos_of_nonpos ht.le hn
    simp only [comp_apply] at hg hx
    linarith only [hg,hx]
  filter_upwards [hv] with t ht
  rw [u.panel_eq] at ht
  exact (mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos (u.inner t)) (u.pos t))).mp
    (by rwa [mul_left_comm] at ht)

theorem Flight.centers : Tendsto u.time (𝓝[>] 0) atBot ∧ Tendsto u.time atTop atTop := by
  constructor
  · refine tendsto_atBot.2 fun t => ?_
    filter_upwards [Ioo_mem_nhdsGT (u.pos t)] with x hx
    exact u.mono.le_iff_le.mp (by rw [(u.clock hx.1).2]; exact hx.2.le)
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_gt_atTop (u.y t)] with x hx
  exact u.mono.le_iff_le.mp (by rw [(u.clock ((u.pos t).trans hx)).2];exact hx.le)
end Chambers.Bautin.Sky
