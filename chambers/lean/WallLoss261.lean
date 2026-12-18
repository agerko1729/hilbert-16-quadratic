import WallGarden261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable (p:Params)
def hinge:=2*p.j*(p.b+p.k)*p.v+(2*p.k*p.v+p.k+3*p.v^2+2*p.v)*(p.b-p.v)
def residual:=
  let b:=p.b;let k:=p.k;let v:=p.v
  (-6*b^2*k*v+6*b^2*v^2+b*k^2+3*b*k*v^2+7*b*k*v+3*b*v^3-6*b*v^2-k^3+
    3*k^2*v^2+3*k^2*v-2*k^2-3*k*v^3+4*k*v^2+4*k*v)
def gap:=p.b-p.v
def ratio (x:ℝ):=(p.residual+(-3*p.hinge*p.num)/x^2)/(p.v*(p.b+p.k))
def safe:=p.ratio (max p.gap p.b)
def price:= -p.safe/(2*(p.k*p.di))
variable {p}
theorem Track.speed_gap (h:Track p):p.dB-p.dj=p.gap*p.ratio p.gap:=by
  have hh:=h.minus.ne'
  have ha:=h.plus.ne'
  have hb:=h.toCore.toSeed.vn
  unfold dB dj A T ratio gap;field_simp
  unfold residual hinge S R num H c B i j;ring
theorem Track.safe_gap (h:Track p):p.gap*p.safe≤p.dB-p.dj:=by
  rw [h.speed_gap]
  apply mul_le_mul_of_nonneg_left _ h.minus.le
  unfold safe
  rcases mul_pos_iff.mp h.side with ⟨hk,hv⟩|⟨hk,hv⟩
  · have ht:p.gap≤p.b:=sub_le_self _ hv.le
    rw [max_eq_right ht]
    have hn:0≤p.hinge:=by
      have ha:=h.plus;have hb:=h.minus;have hc:=h.other
      unfold hinge;positivity
    have he:0≤ -3*p.hinge*p.num:=mul_nonneg_of_nonpos_of_nonpos (by linarith only [hn]) h.sign
    unfold ratio
    apply div_le_div_of_nonneg_right _ (mul_pos hv h.plus).le
    exact add_le_add_right (div_le_div_of_nonneg_left he (sq_pos_of_pos h.minus)
      (pow_le_pow_left₀ h.minus.le ht _)) _
  rw [max_eq_left (show p.b≤p.gap by unfold gap;linarith only [hv])]
theorem Rim.cprice (h:Rim p):ContinuousAt price p:=by
  have hm:(max p.gap p.b)^2≠0:=(sq_pos_of_pos (h.pos.trans_le (le_max_right ..))).ne'
  have hs:p.v*(p.b+p.k)≠0:=mul_ne_zero h.toSeed.vn h.plus.ne'
  have hp:2*(p.k*p.di)≠0:=(mul_pos (by norm_num) h.force).ne'
  have hh:=h.plus.ne'
  unfold price safe ratio Params.gap di A S residual hinge num H c i j b k v at *
  fun_prop (disch:=assumption)
end Chambers.Sct.Hold.Wall.Params