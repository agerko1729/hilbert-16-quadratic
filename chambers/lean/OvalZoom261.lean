import OvalRecover261
import OvalTube261
import TrioFrame261
open Set
noncomputable section
namespace Chambers.Fence.Fact
open Chambers.Affine
open Offset (Raw)
variable {a b : ℝ} {p : Raw} {m n : Plane}

def dilate (p : Raw) (a b : ℝ) : Raw :=
  ⟨p.q,a/b*p.B,(a/b)^2*p.C,a*p.d,a^2/b*p.e,a^2*p.j,a*b*p.g⟩
def axes (a b : ℝ) : Matrix2 := ((a,0),(0,b))
def zoom (a b : ℝ) (z : Plane) := (a*z.1,b*z.2)
@[simp] theorem axes_spec (z : Plane) : act (axes a b) z=zoom a b z := by simp [axes,act,zoom]
@[simp] theorem axes_det : determinant (axes a b) = a*b := by simp [determinant,wedge,axes]
theorem dilate_spec (ha : a≠0) (hb : b≠0) : Pushes (axes a b) 0 (a • p.make) (dilate p a b).make := by
  refine ⟨by rw [axes_det];exact mul_ne_zero ha hb,?_⟩
  intro z
  change hom (dilate p a b).make (act (axes a b) z.1+z.2 • 0) z.2 =
    act (axes a b) (hom (a • p.make) z.1 z.2)
  ext <;> simp [zoom,dilate,hom,Raw.make] <;> field_simp
theorem zoom_onto (ha : a≠0) (hb : b≠0) : Function.Surjective (zoom a b) := by
  intro z;refine ⟨(z.1/a,z.2/b),?_⟩
  ext <;> simp [zoom,mul_div_cancel₀ _ ha,mul_div_cancel₀ _ hb]

theorem dilate_zero (ha : a≠0) (hb : b≠0) (u : Plane) :
    vel (dilate p a b).make (zoom a b u)=0 ↔ vel p.make u=0 := by
  have hi := (dilate_spec (p:=p) ha hb).forward u
  rw [axes_spec,add_zero,axes_spec] at hi
  rw [hi]
  have hh : vel (a • p.make) u=a • vel p.make u := by ext <;> simp [vel,hom] <;> ring
  rw [hh]
  simp [zoom,Prod.ext_iff,ha,hb]
theorem dilate_tr (hb : b≠0) (u : Plane) :
    tr (dilate p a b).make (zoom a b u)=a*tr p.make u := by
  simp [zoom,dilate,tr,Raw.make];field_simp
theorem dilate_det (hb : b≠0) (u : Plane) :
    det (dilate p a b).make (zoom a b u)=a^2*det p.make u := by
  simp [zoom,dilate,det,Raw.make];field_simp
theorem dilate_ends (h : Ends p m n) (ha : 0<a) (hb : 0<b) :
    Ends (dilate p a b) (zoom a b m) (zoom a b n) := by
  have hg : (a/b*p.B)^2+4*(1-p.q)*((a/b)^2*p.C)<0 := by
    rw [show (a/b*p.B)^2+4*(1-p.q)*((a/b)^2*p.C)=(a/b)^2*(p.B^2+4*(1-p.q)*p.C) by ring]
    exact mul_neg_of_pos_of_neg (by positivity) h.gap
  refine ⟨⟨h.lo,h.hi,hg,mul_pos (mul_pos ha hb) h.offset⟩,mul_pos hb h.high,mul_neg_of_pos_of_neg hb h.low,
    (dilate_zero ha.ne' hb.ne' m).mpr h.top,(dilate_zero ha.ne' hb.ne' n).mpr h.bot,?_,?_,?_⟩
  · rw [dilate_det hb.ne'];exact mul_pos (sq_pos_of_pos ha) h.dm
  · rw [dilate_det hb.ne'];exact mul_pos (sq_pos_of_pos ha) h.dn
  intro z hz
  obtain ⟨y,rfl⟩ := zoom_onto ha.ne' hb.ne' z
  rcases h.list _ ((dilate_zero ha.ne' hb.ne' _).mp hz) with hh|hh <;> simp [hh]

theorem dilate_size (ha : a≠0) (hb : b≠0) (u : Plane) :
    sizes p.make u=sizes (dilate p a b).make (zoom a b u) := by
  rw [sizes_scale ha,(dilate_spec (p:=p) ha hb).sizes_eq,axes_spec,add_zero]

theorem standardize (h : Ends p m n) (hp : p.make∈U) :
    ∃ (u : Shape) (b a : ℝ), u.Base ∧ b^2<u.width ∧ 0<a ∧ b=a*m.2*p.B ∧
      JoinedIn U p.make (u.F b) ∧ sizes p.make m=sizes (u.F b) M ∧ sizes p.make n=sizes (u.F b) u.N ∧
      tr (u.F b) M=a*tr p.make m ∧ tr (u.F b) u.N=a*tr p.make n := by
  have hx := congrArg Prod.snd h.top
  simp [vel,hom,Raw.make] at hx
  have hm : m.1<0 := neg_of_mul_neg_left (by linarith only [hx,h.offset] : m.1*m.2<0) h.high.le
  let a := (-m.1)⁻¹
  let c := m.2⁻¹
  have ha : 0<a := inv_pos.mpr (neg_pos.mpr hm)
  have hc : 0<c := inv_pos.mpr h.high
  let q := dilate p a c
  have he : zoom a c m=M := by simp [zoom,M,a,c,hm.ne,h.high.ne']
  have hp' := joined_scale hp ha
  have hj : JoinedIn U p.make q.make := hp'.trans
    ((dilate_spec ha.ne' hc.ne').joined (by rw [axes_det];exact mul_pos ha hc) hp'.target_mem)
  have hh := dilate_ends h ha hc
  rw [he] at hh
  obtain ⟨u,hu,hg,hn,hy⟩ := recover hh
  refine ⟨u,q.B,a,hu,hg,ha,by simp [q,dilate,c],?_⟩
  have hF : u.F q.B=q.make := congrArg Raw.make hy
  rw [hF,←he,hn]
  exact ⟨hj,dilate_size ha.ne' hc.ne' _,dilate_size ha.ne' hc.ne' _,dilate_tr hc.ne' _,dilate_tr hc.ne' _⟩
end Chambers.Fence.Fact
