import AscendDuneAxes261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

variable {u : Site} {r : ℝ}
def axis (p : Raw) (r t : ℝ) : Site :=
  (((r+(Tests.chart p).D r)/r,1/p.q),(p.d+2*p.q*t,t),(p.q*(p.j+p.d*t+p.q*t^2-r*p.g),r*p.g))
def basis (p : Raw) (r : ℝ) : Matrix2 := ((p.q,0),(-p.q*r,r))
def offset (p : Raw) (t : ℝ) : Plane := (-p.q*t,0)

theorem to_axes (hq : 0<p.q) (hk : p.q<1) (he : (Tests.chart p).angularRoot r)
    (hd : 0<r*(Tests.chart p).D r) :
    ∃ u : Site,∃M v,Canvas u ∧ 0<Affine.determinant M ∧ Pushes M v p.make u.emit := by
  let D := (Tests.chart p).D r
  have hr : r≠0 := left_ne_zero_of_mul hd.ne'
  have hs : r+D≠0 := by
    intro ht
    change 0<r*D at hd
    rw [eq_neg_of_add_eq_zero_right ht] at hd
    nlinarith only [hd,sq_nonneg r]
  let t:= -(p.d*r+p.e)/(r+D)
  have ht : t*(r+D)+(p.d*r+p.e)=0 := by rw [show t*(r+D)= -(p.d*r+p.e) from div_mul_cancel₀ _ hs];ring
  have hD : D=p.B-2*(1-p.q)*r := rfl
  have hC : p.C=(1-p.q)*r^2-p.B*r := by
    change (1-p.q)*r^2-p.B*r-p.C=0 at he
    linarith only [he]
  let u:=axis p r t
  let M:=basis p r
  let b:=offset p t
  have hv : 1<u.M := by
    change 1<(r+D)/r
    rw [add_div,div_self hr]
    have : 0<D/r := (div_pos_iff.mpr (mul_pos_iff.mp (mul_comm r D ▸ hd)))
    linarith only [this]
  have hn : 1<u.N := (one_lt_div hq).mpr hk
  have hM : Affine.determinant M=p.q*r := by simp [M,basis,Affine.determinant,wedge]
  have ha : Pushes M b p.make u.emit := by
    apply Binest.push_vel (by rw [hM];exact mul_ne_zero hq.ne' hr)
    intro z
    rw [Site.eval]
    have he : vel p.make z=(p.q*z.1^2+p.B*z.1*z.2+p.C*z.2^2+p.d*z.1+p.e*z.2+p.j,z.1*z.2+p.g) := by
      ext <;> simp [vel,hom,Raw.make] <;> ring
    rw [he,hC,show p.e= -p.d*r-t*(r+D) by linarith only [ht]]
    dsimp only [act,u,b,M,axis,basis,offset,Site.M,Site.N,Site.e,Site.l,Site.a,Site.b]
    rw [show (Tests.chart p).D r=D from rfl,hD]
    ext <;> dsimp <;> field_simp <;> ring
  rcases ha.nonsingular.lt_or_gt with h|h
  · have hp := ha.comp u.switch_vel
    have hg : 0<Affine.determinant (Affine.compose Site.switch M) := by
      rw [det_comp];exact mul_pos_of_neg_of_neg (by norm_num [Site.switch,Affine.determinant,wedge]) h
    exact ⟨u.flip,_,_,⟨hn,hv⟩,hg,hp⟩
  exact ⟨u,_,_,⟨hv,hn⟩,h,ha⟩

theorem axes (h : x∈Last.sector n 2 0) :
    ∃u m,Ready n u m ∧ JoinedIn U x.val u.emit := by
  obtain ⟨p,a,hp,hj,hq,hk,hC,hg⟩ := direct h
  obtain ⟨r,hr,hd⟩ := (Tests.chart p).other_root hg (mul_neg_of_pos_of_neg (sub_pos.mpr hk) hC)
  obtain ⟨u,M,v,hu,hd,he⟩ := to_axes hq hk hr hd
  have ht := hj.trans (he.joined hd hj.target_mem)
  exact ⟨_,_,⟨hu,Duets.OneEach.same_pure ((Duets.OneEach.pure_iff x.2.1).mpr h.2.1) ht,Duets.push he hd hp⟩,ht⟩
end Chambers.Ascend.Dune
