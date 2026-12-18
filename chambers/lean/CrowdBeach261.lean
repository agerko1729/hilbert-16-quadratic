import CrowdLand261

/-! The strong alignment chamber. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Beach
open Offset (Raw)
abbrev P := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def pool : Set P := Ioo 0 1 ×ˢ Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0
def q (p : P) := p.1
def x (p : P) := p.2.1
def u (p : P) := p.2.1+p.2.2.1
def y (p : P) := p.2.2.2.1
def b (p : P) := p.2.2.2.2.1
def c (p : P) := p.2.2.2.2.2
def d (p : P) := -q p*(x p+u p)
def j (p : P) := q p*x p*u p
def B (p : P) := (b p-d p)/y p
def C (p : P) := -(c p+(B p)^2)/(4*(1-q p))
def E (p : P) := -(j p+C p*(y p)^2)/y p
def raw (p : P) : Raw := ⟨q p,B p,C p,d p,E p,j p,0⟩
def form (p : P) := (raw p).make

theorem ground {p : P} (h : p∈pool) : Ground (raw p) (x p) (u p) (y p) := by
  have hy : 0<y p := h.2.2.2.1
  have hq : q p<1 := h.1.2
  have hb : 0<b p := h.2.2.2.2.1
  have hc : 0<c p := h.2.2.2.2.2
  have hn : 4*(1-q p)≠0 := by linarith only [hq]
  have hu : C p*(4*(1-q p))= -(c p+(B p)^2) := div_mul_cancel₀ _ hn
  have hv : E p*y p= -(j p+C p*(y p)^2) := div_mul_cancel₀ _ hy.ne'
  have hw : B p*y p=b p-d p := div_mul_cancel₀ _ hy.ne'
  refine ⟨⟨h.1.1,hq,?_⟩,rfl,h.2.1,lt_add_of_pos_right _ h.2.2.1,hy,rfl,rfl,?_,?_⟩
  · dsimp only [raw];linarith only [hc,hu]
  · dsimp only [raw];linarith only [hv]
  dsimp only [raw];linarith only [hb,hw]

theorem represent {r : Raw} {X U Y : ℝ} (h : Ground r X U Y) : ∃p∈pool,form p=r.make := by
  let p : P := (r.q,X,U-X,Y,r.d+r.B*Y,-(r.B^2+4*(1-r.q)*r.C))
  refine ⟨p,⟨⟨h.lo,h.hi⟩,h.positive,sub_pos.mpr h.big,h.high,h.heat,neg_pos.mpr h.gap⟩,?_⟩
  have hd : d p=r.d := by rw [h.d_eq];unfold d q x u p;dsimp only;ring
  have hj : j p=r.j := by rw [h.j_eq];unfold j q x u p;dsimp only;ring
  have hB : B p=r.B := by
    rw [B,hd];change (r.d+r.B*Y-r.d)/Y=r.B;field_simp [h.high.ne'];ring
  have hC : C p=r.C := by
    rw [C,hB];unfold q c p;dsimp only
    apply (div_eq_iff (show 4*(1-r.q)≠0 by linarith only [h.hi])).mpr;ring
  have hE : E p=r.e := by
    rw [E,hj,hC];change -(r.j+r.C*Y^2)/Y=r.e
    apply (div_eq_iff h.high.ne').mpr;linarith only [h.root]
  rw [form,raw,hB,hC,hE,hj,hd,←h.flat];rfl

theorem paths : IsPathConnected pool := by
  have hc : Convex ℝ pool := by
    unfold pool
    repeat' first | apply Convex.prod | exact convex_Ioi _ | exact convex_Ioo _ _
  exact hc.isPathConnected ⟨(1/2,1,1,1,1,1),by norm_num [pool]⟩
theorem cont : ContinuousOn form pool := by
  intro p hp
  have hh : 0<p.2.2.2.1 := hp.2.2.2.1
  have hq : p.1<1 := hp.1.2
  have he := hh.ne'
  have hn : 4*(1-p.1)≠0 := by linarith only [hq]
  unfold form raw Raw.make E C B b c d j q x u y
  dsimp only;fun_prop
theorem joins {r t : Raw} {X V Y R S T : ℝ} (h : Ground r X V Y) (k : Ground t R S T) :
    JoinedIn U r.make t.make := ((paths.image' cont).joinedIn _ (represent h) _ (represent k)).mono (by
      rintro _ ⟨p,hp,rfl⟩;exact (ground hp).regular)
end Chambers.Fence.Crowd.Beach
